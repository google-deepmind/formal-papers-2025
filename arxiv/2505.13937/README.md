# On Quantum Context-Free Grammars (`arXiv:2505.13937`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Quantum Context-Free Grammars* by Merina Aruja, Lisa Mathew, and
Jayakrishna Vijayakumar (`arXiv:2505.13937`), proved unconditionally under standard Lean axioms
inside `namespace Papers.arxiv_2505_13937`.

## Source & Attribution

- **Title**: *On Quantum Context-Free Grammars*
- **Author(s)**: Merina Aruja, Lisa Mathew, Jayakrishna Vijayakumar
- **Copyright**: Copyright © 2025 Merina Aruja, Lisa Mathew, Jayakrishna Vijayakumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13937 (`arXiv:2505.13937v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all definitions (Definitions 1–7), the finite single-step branching
observation (`main.tex:219`), and the full quantitative analysis of Example 1 (`main.tex:244-304`)
from `main.tex` on top of Mathlib's `ContextFreeGrammar`,
`EuclideanSpace ℂ (Fin n)`, and `Matrix.unitaryGroup` together with `CslibFrontier`'s
`Matrix.mem_unitaryGroup_iff_orthonormal_rows` and `Matrix.mem_unitaryGroup_iff_orthonormal_cols`.

During formalization, **Theorem 1** (`main.tex:236-243`, claiming that a QCFG is unitary under
Definition 7 if and only if it satisfies the well-formedness conditions (1), (2a), and (2b)) was
found to be false in both directions even on finite, non-degenerate QCFGs. Accordingly, Theorem 1
is formally refuted in both directions under standard Lean axioms alongside an unconditional
standing-hypothesis non-vacuity witness, while Example 1 — which is logically independent of
Theorem 1 — is proved in full.

## Formalization Notes

1. **Statement discrepancy in Theorem 1 (`main.tex:236-243`, `arXiv:2505.13937`)**
   (negated in `Papers.arxiv_2505_13937.theorem_1_refuted_iff`,
   `Papers.arxiv_2505_13937.theorem_1_refuted_backward`,
   `Papers.arxiv_2505_13937.theorem_1_refuted_backward_scalar`,
   `Papers.arxiv_2505_13937.twoTerminalCounterexample_not_isUnitaryEvolution_b`,
   `Papers.arxiv_2505_13937.theorem_1_refuted_forward`, and
   `Papers.arxiv_2505_13937.unitaryNotSepACounterexample_not_satisfiesSumSeparabilityA`,
   with joint standing-hypothesis non-vacuity witness
   `Papers.arxiv_2505_13937.standing_hypotheses_nonvacuous`):
   Both directions fail under all standing non-degeneracy hypotheses
   (`Papers.arxiv_2505_13937.QuantumCFG.IsNonDegenerate`), under both unrestricted and leftmost
   evolution matrices, for both scalar (`dim = 1`) and higher-dimensional (`dim ≥ 2`) amplitudes,
   and across strong, standard, and weak (sum-form) readings of Conditions (2a) and (2b).
   Downstream results not formalized (depend on Theorem 1): None (Example 1 is independent of
   Theorem 1 and is formalized in full).
   - *Well-formedness does not imply unitarity*: Under Definition 6 (`main.tex:204-206`), rows of
     `U_a` are indexed by generated sentential forms with at least one nonterminal, while columns
     are indexed by pairs `(w, r)` where `w` contains `a` and `r` derives `w`. First, whenever a
     nonterminal `A` has two or more nonzero productions summing to squared norm `1`, each
     individual production has squared norm `< 1`; any column `(w, r)` with a unique predecessor
     then has squared norm `< 1`, and a finite unitary evolution matrix must also have equal row
     and column counts (`card_rowIndex_eq_card_colIndex_of_isUnitaryEvolution`). Both
     `branchingCounterexample` (`1 × 2`, `dim = 2`) and `scalarBranchingCounterexample` (`3 × 4`,
     `dim = 1`) satisfy well-formedness yet have column squared norm `1/2 ≠ 1`. Second, restricting
     columns to sentential forms containing `a` drops any one-step transition whose target lacks
     `a`, leaving row `I` of `U_b` identically zero in both `twoTerminalCounterexample` and
     Example 1 (`exampleGrammar_not_isUnitaryEvolution_b`).
   - *Unitarity does not imply well-formedness*: Because `U_a` omits derived sentential forms that
     do not contain `a` (such as nonterminal-only rewrites `I → A`), a grammar can have `U_a = I₂`
     (unitary) while `I` violates Condition (1) and Condition (2b)
     (`unitaryNotWellFormedCounterexample`), or Condition (1) and Condition (2a)
     (`unitaryNotSepACounterexample`).
2. **Derivation semantics and separability in Example 1 (`main.tex:244-304`, `arXiv:2505.13937`)**:
   - The derivation counts in `main.tex:264-302` (unique derivation for `ab` and two derivations
     for `aⁿbⁿ` when `n ≥ 2`) correspond to leftmost derivations (`LeftmostDeriv`), which are
     formalized directly and classified completely in `exampleGrammar_leftmostDeriv_cases`.
   - Among leftmost-reachable sentential forms, the only two distinct rules deriving the same
     sentential form are `I → aB` and `A → a` (on `aᵐBᵐ`), which are orthogonal
     (`exampleGrammar_leftmost_collision_orthogonal`). Under unrestricted derivations, however,
     `aAbB → aabB` (via `A → a`) and `aaBB → aabB` (via `B → b`) derive the same reachable
     sentential form `aabB` while `⟨c(A → a), c(B → b)⟩ = i ≠ 0`
     (`exampleGrammar_not_satisfiesSeparabilityA`).
   - Moreover, Example 1 itself is not unitary under Definition 7: row `I` of `U_b` is zero
     (`exampleGrammar_not_isUnitaryEvolution_b`) and column `(aIB, I → aIB)` of `U_a` has squared
     norm `1/3 ≠ 1` (`exampleGrammar_not_isUnitaryEvolution_a`).
3. **Minor typesetting adjustments in `main.tex`**:
   - `main.tex:127` writes the derivation chain product upper limit as `n` (grammar dimensionality)
     instead of `m` (derivation length); formalized with the chain length in `QuantumCFG.derivAmp`.
   - `main.tex:286` omits a leading minus sign on the second coordinate in an intermediate step of
     the second derivation (restored in `main.tex:290`); formalized directly via
     `exampleGrammar_derivTwo_amp`.
   - `main.tex:292` contains an extra closing `\Big)^n` in the third coordinate of the total
     amplitude vector for `aⁿbⁿ`; formalized with the intended coordinate in
     `exampleGrammar_wordAmp_anbn`.

## Module Structure & Source Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2505_13937.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 & Remark 1 (`main.tex:116-123`) | `QuantumRule`, `QuantumGrammar`, `QuantumCFG` | `Defs.lean` |
| Derivations, `R(A)`, `c(w)`, `f(w)` (`main.tex:125-141`) | `QuantumCFG.ruleOutputs`, `LeftmostRewrites`, `LeftmostDeriv`, `QuantumCFG.derivAmp`, `QuantumCFG.wordAmp`, `QuantumCFG.wordProb`, `QuantumCFG.IsWellFormedLanguage` | `Defs.lean` |
| Definition 2 (`main.tex:142-144`) | `QuantumGrammar.IsContextFree`, `QuantumCFG.toQuantumGrammar`, `QuantumCFG.toQuantumGrammar_isContextFree` | `Defs.lean` |
| Definitions 3–4 (`main.tex:146-151`) | `inner_eq_sum_conj_mul`, `AreOrthogonal`, `areOrthogonal_iff_sum_eq_zero` | `Defs.lean` |
| Definition 5 (`\label{Uni}`, `main.tex:152-158`) | `mem_unitaryGroup_iff_mul_conjTranspose_and_conjTranspose_mul`, `mem_unitaryGroup_iff_isUnit_and_inv_eq_conjTranspose`, `mem_unitaryGroup_iff_orthonormal_rows'`, `mem_unitaryGroup_iff_orthonormal_cols'` | `Defs.lean` |
| Definitions 6–7 (`main.tex:204-209`) | `RowIndex`, `ColIndex`, `LeftmostColIndex`, `QuantumCFG.evolutionMatrix`, `QuantumCFG.IsUnitaryEvolution`, `QuantumCFG.IsUnitary` (and leftmost variants) | `Defs.lean` |
| Finite branching & support (`main.tex:219`) | `QuantumCFG.finite_one_step_from`, `QuantumCFG.finite_one_step_to`, `QuantumCFG.evolutionMatrix_row_finite_support`, `QuantumCFG.evolutionMatrix_col_finite_support`, `QuantumCFG.card_rowIndex_eq_card_colIndex_of_isUnitaryEvolution`, `QuantumCFG.isUnitaryEvolution_iff_mem_unitaryGroup` | `FiniteSupport.lean` |
| Well-formedness Conditions (1), (2a), (2b) (`main.tex:218-234`) | `QuantumCFG.SatisfiesRowNorm`, `QuantumCFG.SatisfiesSeparabilityA`, `QuantumCFG.SatisfiesPairwiseSeparabilityB`, `QuantumCFG.SatisfiesSumSeparabilityB`, `QuantumCFG.SatisfiesWellFormedness` | `Defs.lean` |
| Theorem 1 (`main.tex:236-243`, **refuted**) | `theorem_1_refuted_iff`, `theorem_1_refuted_backward`, `theorem_1_refuted_backward_scalar`, `theorem_1_refuted_forward`, `standing_hypotheses_nonvacuous` | `Refutation.lean`, `RefutationForward.lean` |
| Example 1 (`main.tex:244-304`) | `exampleGrammar`, `exampleGrammar_satisfiesRowNorm`, `exampleGrammar_satisfiesPairwiseSeparabilityB`, `exampleGrammar_leftmost_collision_orthogonal`, `exampleGrammar_derivOne_amp`, `exampleGrammar_derivTwo_amp`, `exampleGrammar_wordAmp_ab`, `exampleGrammar_wordProb_ab`, `exampleGrammar_wordAmp_anbn`, `exampleGrammar_wordProb_anbn`, `exampleGrammar_wordProb_anbn_lt_one`, `exampleGrammar_isWellFormedLanguage` | `Example.lean` |

## Upstream Declarations Reused

- **Mathlib**: `ContextFreeRule`, `ContextFreeGrammar`, `ContextFreeRule.Rewrites`,
  `ContextFreeGrammar.Produces`, `ContextFreeGrammar.Derives`, `ContextFreeGrammar.Generates`,
  `ContextFreeGrammar.language`, `Symbol` (`Mathlib.Computability.ContextFreeGrammar`);
  `EuclideanSpace`, `EuclideanSpace.norm_sq_eq`, `PiLp.inner_apply`
  (`Mathlib.Analysis.InnerProductSpace.PiL2`); `Matrix.unitaryGroup`,
  `Matrix.mem_unitaryGroup_iff`, `Matrix.mem_unitaryGroup_iff'`, `Matrix.UnitaryGroup.det_isUnit`
  (`Mathlib.LinearAlgebra.UnitaryGroup`).
- **CslibFrontier**: `Matrix.mem_unitaryGroup_iff_orthonormal_rows`,
  `Matrix.mem_unitaryGroup_iff_orthonormal_cols`
  (`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`).
