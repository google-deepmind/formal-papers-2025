# Distinguishing Symmetric Digraphs by Proper Arc-Colourings of Type I

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `arxiv_version.tex` (`arXiv:2506.13979v1`; published in *Discrete Mathematics*, 2026, DOI `10.1016/j.disc.2025.114816`).

All main theorems, propositions, and observations of the paper hold as stated (with the standard graph-theoretic tacit index bound `k ≥ 1` for nontrivial paths `P_{2k}` and `P_{2k+1}` in Observation 3). During formalization, two minor discrepancies in an intermediate inclusion-exclusion table and an unguarded conjecture range were identified and addressed with compiling Lean 4 counterexamples and repairs:

### 1. Transposed Case Conditions in the Inclusion-Exclusion Term `m₁` (Section 3, lines 246–249)

- **Source location**: `arxiv_version.tex`, Section 3 (Proof of Theorem 4), lines 246–249 (`arXiv:2506.13979v1`).
- **Note**: For two distinct ordered pairs `(α, β) ≠ (α₁, β₁)` with `α ≠ β` and `α₁ ≠ β₁`, the displayed piecewise formula for `m₁` (the number of `\lfloor k/2 \rfloor`-element lists `L` satisfying both `α ∈ L, β ∉ L` and `α₁ ∈ L, β₁ ∉ L`) lists:
  - `m₁ = \binom{k - 4}{\lfloor k/2 \rfloor - 2}` when `{α, β} ∩ {α₁, β₁} = {α, β}`, and
  - `m₁ = 0` when `{α, β} ∩ {α₁, β₁} = ∅`.

  These two case conditions are transposed: when `{α, β} ∩ {α₁, β₁} = {α, β}` with `(α, β) ≠ (α₁, β₁)`, necessarily `α₁ = β` and `β₁ = α`, so no list can contain `α` while excluding `α` (`m₁ = 0`). Conversely, when `{α, β} ∩ {α₁, β₁} = ∅`, the four colours `α, β, α₁, β₁` are pairwise distinct, and the lists containing `{α, α₁}` and avoiding `{β, β₁}` number `\binom{k - 4}{\lfloor k/2 \rfloor - 2}` (which the paper itself uses on line 254 when computing `2 \cdot 6 - 2 = 10` free lists for `k = 6`).
- **Compiling counterexample**: `Papers.arxiv_2506_13979.card_inter_admissibleLists_six_disjoint_eq_two` (`Papers/arxiv_2506_13979/ListFramework.lean`), showing for `k = 6` and disjoint pairs `(3, 0)` and `(4, 1)` that `m₁ = 2 ≠ 0`.
- **Amended statements**: `Papers.arxiv_2506_13979.card_inter_admissibleLists` and `Papers.arxiv_2506_13979.card_union_admissibleLists` (`Papers/arxiv_2506_13979/ListFramework.lean`), from which all subsequent bounds for `Δ ∈ {7, 8, 9, 10, 11, 12}` follow without change.

### 2. Small-Order Range of the Section 4 Conjecture (Section 4, lines 398–400)

- **Source location**: `arxiv_version.tex`, Section 4 (Forbidden monochromatic 2-paths only), Conjecture 11 (lines 398–400, `arXiv:2506.13979v1`).
- **Note**: The conjecture states
  $$\chi'_{D_2}(\overleftrightarrow{K_n}) = \chi'_2(\overleftrightarrow{K_{\lceil n/2 \rceil}}) + 1$$
  without specifying a lower bound on `n`. For `n = 3` and `n = 4`, `\lceil n/2 \rceil = 2` hits the bipartite exception `\chi'_2(\overleftrightarrow{K_2}) = 1`, giving a right-hand side of `1 + 1 = 2`, whereas `\chi'_{D_2}(\overleftrightarrow{K_3}) = 3` and `\chi'_{D_2}(\overleftrightarrow{K_4}) = 4`. (For `n = 1, 2`, `\chi'_{D_2}(\overleftrightarrow{K_1}) = 0 ≠ 1` and `\chi'_{D_2}(\overleftrightarrow{K_2}) = 2 ≠ 1`.)
- **Compiling counterexamples**: `Papers.arxiv_2506_13979.conjecture_unguarded_false_three` and `Papers.arxiv_2506_13979.conjecture_unguarded_false_four` (`Papers/arxiv_2506_13979/TwoPathOnly.lean`), built on `completeGraph (Fin 3)` and `completeGraph (Fin 4)`.
- **Amended conjecture & base case**: `Digraph.DistTwoPathCompleteConjecture` (`PaperLib/Combinatorics/Digraph/ArcColoring.lean`) states the conjecture for all `n ≥ 5`, and `Papers.arxiv_2506_13979.distTwoPathArcChromaticIndex_completeGraph_five_eq` (`Papers/arxiv_2506_13979/TwoPathOnly.lean`) verifies the equality unconditionally at `n = 5` (`4 = 3 + 1`).

## Source & Attribution

- **Title**: *Distinguishing symmetric digraphs by proper arc-colourings of type I*
- **Author(s)**: Rafał Kalinowski, Monika Pilśniak, Magdalena Prorok
- **Copyright**: Copyright © 2026 Rafał Kalinowski, Monika Pilśniak, Magdalena Prorok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13979 (`arXiv:2506.13979v1`); DOI: https://doi.org/10.1016/j.disc.2025.114816; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled theorems, propositions, observations, and constructions in `arxiv_version.tex` (`arXiv:2506.13979v1`), built on canonical `SimpleGraph` and `Digraph` carriers (`PaperLib.Combinatorics.Digraph.ArcColoring`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

The open conjecture posed at the end of Section 4 is formulated (with its sharp lower bound `n ≥ 5`, as documented in `## Formalization Notes`) as the canonical predicate `Digraph.DistTwoPathCompleteConjecture : Prop` rather than assumed as an axiom, and verified unconditionally at `n = 5` while disproved at `n = 3` and `n = 4`.

## Module Map

| Module | Source section | Key formalized results |
|:--- |:--- |:--- |
| `PaperLib.Combinatorics.Digraph.ArcColoring` | Section 1 (background & cited Theorem 1) | Proper type-I and 2-path-free arc-colourings, automorphism preservation, fixed vertices, distinguishing arc-colourings, extended (`ℕ∞`) and finite (`ℕ`) arc-chromatic indices, Poljak–Rödl's theorem (`SimpleGraph.typeIArcColorable_toDigraph_iff`, `SimpleGraph.typeIArcChromaticIndex_toDigraph`), and `Digraph.DistTwoPathCompleteConjecture`. |
| `Papers.arxiv_2506_13979.SpecialFamilies` | Sections 1–2 & `Δ ≤ 2` base cases | Poljak–Rödl specialization, Proposition 2 (`K_n`), Observation 3 (`P_{2k}`, `P_{2k+1}`, `C_n`), Proposition 5 (`K_{1,Δ}` and unbounded `χ'_{D_{1,2}} - χ'_{1,2}` gap), and the `Δ ≤ 2` base case of Theorem 4. |
| `Papers.arxiv_2506_13979.ListFramework` | Section 3 (framework & inequalities) | Ceiling-sqrt arithmetic bounds, binomial inequality `\binom{k-2}{\lfloor k/2 \rfloor - 1} \ge k^2/4 + 1` for `k ≥ 8`, exact 4-case inclusion-exclusion formula for `m₁` and `m`, `Δ = 9` duplicate-pair lemma, and the BFS stage engine (`BFSState`, `BFSStageSlice`). |
| `Papers.arxiv_2506_13979.LargeDegrees` | Section 3 (`Δ ≥ 7`) | Complete BFS stage extension and proof of `χ'_{D_{1,2}}(\overleftrightarrow{G}) ≤ ⌈2 √Δ⌉₊` for `Δ ≥ 13`, `Δ ∈ {7, 8, 10, 11, 12}`, and `Δ = 9`. |
| `Papers.arxiv_2506_13979.DegreeFiveSix` | Section 3 (`Δ ∈ {5, 6}`) | Complete BFS stage extension and proof of `χ'_{D_{1,2}}(\overleftrightarrow{G}) ≤ 5 = ⌈2 √Δ⌉₊` for `Δ ∈ {5, 6}`. |
| `Papers.arxiv_2506_13979.DegreeThree` | Section 3 (Figure 2 & `Δ = 3`) | Faithful Figure 2 (`K44.png`) 3-colouring and exact value `χ'_{D_{1,2}}(\overleftrightarrow{K_{4,4}}) = 3`, proof for `Δ = 3`, and `Fin 4` recolouring/twin helpers. |
| `Papers.arxiv_2506_13979.DegreeFour` | Section 3 (`Δ = 4`) | Complete proof for `Δ = 4` (`k = 4`), including root-twin `K_{4,4}` / `K_{3,4}` (+ matching) initializations and single-/two-parent list modifications. |
| `Papers.arxiv_2506_13979.TwoPathOnly` | Section 4 | Monotonicity `χ'_2 ≤ χ'_{1,2}` and `χ'_{D_2} ≤ χ'_{D_{1,2}}`, Observation 6 (connected bipartite graphs `≠ K_2`), Proposition 7 (`χ'_2(\overleftrightarrow{K_n}) < χ'_{1,2}(\overleftrightarrow{K_n})`), Observation 9 (`χ'_{D_2}(\overleftrightarrow{K_{1,Δ}}) = ⌈2 √Δ⌉₊` for `Δ ≥ 4`, sharpness at `Δ = 3`), odd paths (`χ'_{D_2}(\overleftrightarrow{P_{2k+1}}) = 2`), Proposition 10 (`χ'_{D_2}(\overleftrightarrow{K_n}) < χ'_{D_{1,2}}(\overleftrightarrow{K_n})`), and Section 4 conjecture disproofs (`n = 3, 4`) and base case (`n = 5`). |
| `Papers.arxiv_2506_13979.MainTheorem` | Theorems 4 & Prop 8 | Headline bounds `distTypeIArcChromaticIndex_le_ceil_two_sqrt_maxDegree` and `distTwoPathArcChromaticIndex_le_ceil_two_sqrt_maxDegree`, odd-path strict gap, and concrete non-vacuity witnesses. |

## Verification

```bash
lake build PaperLib.Combinatorics.Digraph.ArcColoring
lake exe axioms --module Papers.arxiv_2506_13979
```
