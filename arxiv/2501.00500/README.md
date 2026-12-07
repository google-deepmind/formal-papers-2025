# Formalization of "A note on Grigoriev and Zaitsev's system CNL$^2_4$"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Missing Consistency Hypothesis in the Canonical Valuation Lemma

- **Source location**: `final_paper19_.tex` (`arXiv:2501.00500`),
  Section 3.1, Lemma 2 (`\label{lem:canonical-valuation1}`, lines 226–241), and Appendix
  (lines 783–790).
- **Note**: Lemma 2 asserts that if $\Sigma$ is a prime theory (defined in
  Section 3.1, line 196 as a set closed under $\vdash$ and satisfying the prime disjunction
  property $A \lor B \in \Sigma \implies A \in \Sigma \text{ or } B \in \Sigma$), then for every
  formula $B \in \mathsf{Form}$, the canonical valuation $v_\Sigma(B)$ characterizes derivability of
  $B$ and $\mathord{\sim} B$ from $\Sigma$ across all four truth values
  $\{\mathbf{1}, \mathbf{i}, \mathbf{j}, \mathbf{0}\}$—in particular,
  $v_\Sigma(B) = \mathbf{1}$ if and only if $\Sigma \vdash B$ and $\Sigma \vdash \mathord{\sim} B$.
- **Why an additional hypothesis is needed**: Under the paper's definition of prime theory, the
  trivial set $\Sigma = \mathsf{Form}$ of all formulas is a prime theory, because every formula
  belongs to $\mathsf{Form}$. For $\Sigma = \mathsf{Form}$, the canonical valuation assigns
  $v_\Sigma(p) = \mathbf{1}$ for every propositional variable $p$, so
  $v_\Sigma(\mathord{\sim} p) = \mathbf{i} \neq \mathbf{1}$, even though both
  $\Sigma \vdash \mathord{\sim} p$ and $\Sigma \vdash \mathord{\sim}\mathord{\sim} p$ hold. In the
  Appendix proof of Lemma 2, the $(\mathord{\sim}\mathord{\sim} 1)$ step deducing
  $\Sigma \not\vdash B$ from $\Sigma \vdash \mathord{\sim} B$ and
  $\Sigma \vdash \mathord{\sim}\mathord{\sim} B$ relies on $\Sigma$ being non-trivial (consistent,
  i.e., $\exists C \in \mathsf{Form},\, \Sigma \not\vdash C$).
- **Counterexample and adjusted formulation (`Papers/arxiv_2501_00500/ProofSystem.lean`)**:
  - `trivialTheory_isPrimeTheory`: proves `IsPrimeTheory (Set.univ : Set (cnlLang.Term P))`.
  - `not_canonicalValuation_trivialTheory` and `not_canonicalValuation_trivialTheory_nat`: prove
    that `(cnlNeg (Term.var p)).realize (canonicalInterp Set.univ) = Val4.vi` while both
    `NDeriv Set.univ (cnlNeg (Term.var p))` and
    `NDeriv Set.univ (cnlNeg (cnlNeg (Term.var p)))` hold.
  - `canonicalValuation_iff_of_consistent`: proves the sharp repaired four-case equivalence under
    the additional hypothesis `∃ C : cnlLang.Term P, ¬ NDeriv Γ C`. Completeness
    (`nDeriv_complete`) holds without modification because Lindenbaum's lemma
    (`exists_primeTheory_superset_not_nDeriv`) yields a prime theory $\Delta$ satisfying
    `¬ NDeriv Δ A`, which is necessarily consistent.

## Source & Attribution

- **Title**: *A note on Grigoriev and Zaitsev's system CNL$^2_4$*
- **Author(s)**: Hitoshi Omori, Jonas R. B. Arenhart
- **Copyright**: Copyright © 2024 Hitoshi Omori, Jonas R. B. Arenhart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00500 (`arXiv:2501.00500v1`); DOI: https://doi.org/10.4204/EPTCS.415.20; EPTCS 415, 2024, pp. 229-243
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, theorems, propositions, lemmas,
corollaries, semantic interpretations, and syntactic/semantic comparisons of Omori and Arenhart
(`arXiv:2501.00500`, `final_paper19_.tex`) in Lean 4 with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- **Sections 2 & 3.3 (`Basic.lean`)**: The propositional language $\mathcal{L} = \{\mathord{\sim},
  \land, \lor\}$ (`cnlLang`), the four-valued carrier `Val4` ($\{\mathbf{1}, \mathbf{i},
  \mathbf{j}, \mathbf{0}\}$), truth-table operations (`val4Neg`, `val4Conj`, `val4Disj`),
  designated values `cnlDesignated` ($\{\mathbf{1}, \mathbf{i}\}$), matrix `cnlMatrix`, semantic
  consequence `cnlSemEntails`, and the four valid and four invalid inferences of Section 3.3.
- **Section 3.1 & Appendix (`ProofSystem.lean`)**: The 15-rule natural deduction calculus
  `NDeriv`, soundness (`nDeriv_sound`), Lindenbaum's prime-theory extension lemma
  (`exists_primeTheory_superset_not_nDeriv`), the canonical valuation (`canonicalInterp`), a
  counterexample to the unguarded prime-theory canonical valuation lemma on `Set.univ`
  (`not_canonicalValuation_trivialTheory`), the sharp repaired truth lemma under consistency
  (`canonicalValuation_iff_of_consistent`), strong completeness (`nDeriv_complete`), and syntactic
  versions of the Section 3.3 inferences.
- **Section 3.2 & Section 4.1 footnotes (`Completeness.lean`)**: Słupecki's criterion instantiated
  on `Val4`, the bounded-algebra functional completeness criterion for expansions of $\langle
  \mathrm{Val4}, \land, \lor \rangle$ (`val4Expansion_isFunctionallyComplete_iff`), explicit
  $\delta_a$ (`cnlDeltaTerm`) and $\mathsf{C}_a$ (`cnlConstTerm`) formulas, functional completeness
  of `cnlMatrix` and of all four Carnapian structures, definitional and Post completeness of
  `NDeriv` via Tokarz's theorem together with the inductive schema extension `NDerivExt`, and
  definitional equivalence between $\mathrm{CNL}^2_4$ and Ruet's system $\mathbf{dCP}$ (`ruetLang`,
  `ruetMatrix`, `cnlToRuet`, `ruetToCnl`).
- **Sections 4, 5 & 6 (`Interpretations.lean`)**: Belnap–Dunn truth values `FDEVal` and Dunn
  relational $\{1, 0\}$ semantics (`dunnSet`, `FDEVal.oneMem`, `FDEVal.zeroMem`), the four
  Carnapian interpretations `option1Matrix`–`option4Matrix` with explicit `cnlLang`-isomorphisms
  `option1Equiv`–`option4Equiv`, pairwise distinctness of all four correspondence maps and
  connective/designation tuples, divergence between truth preservation (`option2TruthMatrix`) and
  non-falsity preservation (`option2Matrix`) on Option 2, invariance of conjunctive and disjunctive
  Dunn truth conditions across all four options, the Option 1 vs. Option 2 negation comparison,
  the Option 2 vs. Option 3 negation incompleteness/inconsistency comparison, and internal
  classical negations (`cnlClassicalNegTerm` and double cyclic negation).

Section 1 and the non-formal philosophical discussion in Sections 5–7 (such as historical commentary
on Quinean meaning variance) are outside the formal scope except for the mathematical claims they
invoke; the `%`-commented draft subsection in `final_paper19_.tex` is not part of the compiled
paper and is excluded. One formal statement discrepancy in Lemma 2 of Section 3.1 is documented
with a compiling counterexample and adjusted formulation in `## Formalization Notes`.

## Section-to-Module Mapping

| Source location (`final_paper19_.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 2 | Language $\mathcal{L}$, 4-valued truth tables, $\mathcal{D}$, $\models_{\mathbf{CNL}^2_4}$ | `Papers/arxiv_2501_00500/Basic.lean` |
| Section 3.1 & Appendix | Natural deduction $\mathcal{R}_{\mathbf{CNL}^2_4}$, soundness, Lindenbaum, canonical valuation, completeness | `Papers/arxiv_2501_00500/ProofSystem.lean` |
| Section 3.2 | Słupecki's criterion, $\delta_a$/$\mathsf{C}_a$ criterion, functional, definitional, and Post completeness | `Papers/arxiv_2501_00500/Completeness.lean` (with `cnlClassicalNegTerm` in `Interpretations.lean`) |
| Section 3.3 | Four valid and four invalid inferences (semantic and syntactic) | `Papers/arxiv_2501_00500/Basic.lean`, `Papers/arxiv_2501_00500/ProofSystem.lean` |
| Section 4 | Options 1–4, Dunn conditions, summary table, Option 2 truth vs. non-falsity divergence | `Papers/arxiv_2501_00500/Interpretations.lean` |
| Section 4.1 footnotes 1–2 | Definitional equivalence of $\mathrm{CNL}^2_4$ and Ruet's $\mathbf{dCP}$ | `Papers/arxiv_2501_00500/Completeness.lean` |
| Sections 5–6 | Common Dunn ground, Option 1 vs. 2, invariant truth conditions, Option 2 vs. 3 negation status, classical negations | `Papers/arxiv_2501_00500/Interpretations.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2501_00500'
```
