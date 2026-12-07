# Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Victor Barroso-Nascimento and German Mejia, *Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic* (`arXiv:2509.10322`), proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic*
- **Author(s)**: Victor Barroso-Nascimento, German Mejia
- **Copyright**: Copyright © 2025 Victor Barroso-Nascimento, German Mejia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10322 (`arXiv:2509.10322v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes all definitions, semantic reductions, preparatory lemmas, main collapse and trivialization theorems, metainferential separation theorems, and paraconsistent comparisons of `arXiv:2509.10322` over an arbitrary universe-polymorphic type of propositional atoms `Atom : Type u`, reusing the upstream propositional language `Cslib.Logic.PL.Proposition` and its defined negation `Cslib.Logic.PL.Proposition.neg` (`A → ⊥`).

In particular:
- **Multi-succedent disjunction reduction** (Corollary 3.14, Theorem 3.15): for nonempty finite succedents $\Delta = \{A_1, \dots, A_n\}$, strict-tolerant validity of $\Gamma \Rightarrow \Delta$ reduces to single-succedent strict-tolerant validity of $\Gamma \Rightarrow (A_1 \lor \dots \lor A_n)$ over minimal and intuitionistic interpretations, and to classical consequence $\Gamma \vDash_c (A_1 \lor \dots \lor A_n)$ over classical interpretations.
- **Generalized Glivenko's Theorem and its minimal-logic failure** (Lemmas 4.1–4.2, Corollary 4.3): $\Gamma \vDash_c A \implies \Gamma \vDash_i \neg\neg A$ is proved directly semantically for arbitrary (possibly infinite) premise sets $\Gamma$ and arbitrary Kripke frames via the double-negation Boolean algebra `Heyting.Regular` of upward-closed sets on the cone above a world and a maximal/prime ideal (`Order.Ideal.IsProper.exists_le_maximal`), while Glivenko's theorem fails for minimal consequence.
- **Inferential collapse and trivialization** (Theorems 4.4–4.7): intuitionistic strict-tolerant consequence collapses to classical consequence ($\Gamma \vDash_{ST}^i A \iff \Gamma \vDash_c A$), whereas minimal strict-tolerant consequence is completely empty ($\forall \Gamma, A,\ \Gamma \nvDash_{ST}^m A$).
- **Metainferential non-triviality and pairwise separation** (Theorem 4.8 and Section 4): minimal strict-tolerant metaconsequence validates nontrivial metainferences (such as $(\Rightarrow A) \vDash_{STM}^m (\Rightarrow A)$ and $(\Rightarrow \bot) \vDash_{STM}^m (\Rightarrow B)$), and the three metaconsequence relations $\vDash_{STM}^m$, $\vDash_{STM}^i$, and $\vDash_{STM}^c$ are pairwise distinct.

## Module Structure

- `Papers/arxiv_2509_10322.lean`: umbrella entry point re-exporting all submodules.
- `Papers/arxiv_2509_10322/Defs.lean`: propositional language (`Formula`, `neg`), Kripke interpretations (`Interpretation`, `forces`, `IsMinimal`, `IsIntuitionistic`, `IsClassical`), truth/falsity (`IsTrue`, `IsFalse`), standard consequence (`minimalEntails`, `intuitionisticEntails`, `classicalEntails`), strict-tolerant consequence (`stMultiEntails`, `STInference`, `stMinimalEntails`, `stIntuitionisticEntails`, `stClassicalEntails`), and metaconsequence (`SatisfiesMetaST`, `metaMinimalEntails`, `metaIntuitionisticEntails`, `metaClassicalEntails`).
- `Papers/arxiv_2509_10322/DisjunctionReduction.lean`: Corollary 3.14, Theorem 3.15, and Section 3 Remarks (II)–(III).
- `Papers/arxiv_2509_10322/Glivenko.lean`: Lemma 4.1 (Generalized Glivenko's Theorem), generalized Glivenko's second theorem ($\Gamma \vDash_c \neg A \iff \Gamma \vDash_i \neg A$), Lemma 4.2, Corollary 4.3, and the paper's two-world minimal countermodel on $\neg a \to (a \to b)$.
- `Papers/arxiv_2509_10322/MainResults.lean`: Theorems 4.4–4.8, metainferential non-triviality and pairwise separation, paraconsistent explosion comparisons, and concrete non-vacuity witnesses.

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2509_10322.*`) |
| :--- | :--- |
| Def. 3.1, Conv. 3.2 (L228–236) | `Formula`, `neg` (reusing `Cslib.Logic.PL.Proposition`, `Proposition.neg`) |
| Defs. 3.3–3.8, Conv. 3.4 (L239–282) | `Interpretation`, `Interpretation.forces`, `Interpretation.IsMinimal`, `Interpretation.IsIntuitionistic`, `Interpretation.IsClassical` |
| Def. 3.9, Remarks (II)–(III) (L287–316) | `Interpretation.IsTrue`, `Interpretation.IsFalse`, `Interpretation.IsIntuitionistic.isFalse_iff_forall_not_forces`, `Interpretation.IsIntuitionistic.not_isTrue_and_isFalse`, `exists_intuitionistic_neither_true_nor_false`, `exists_minimal_true_and_false` |
| Defs. 3.10–3.12 (L319–329) | `minimalEntails`, `intuitionisticEntails`, `classicalEntails`, `classicalEntails_iff_boolEval` |
| Def. 3.13, Defs. 3.16–3.17 (L334–375) | `Interpretation.SatisfiesMultiST`, `stMultiEntails`, `STInference`, `Interpretation.SatisfiesST`, `stIntuitionisticEntails`, `stMinimalEntails`, `stClassicalEntails` |
| Cor. 3.14 (L338–340) | `stMultiEntails_classical_iff_classicalEntails_bigOr` |
| Thm. 3.15 (L348–355) | `stMultiEntails_minimal_iff_stMinimalEntails_bigOr`, `stMultiEntails_intuitionistic_iff_stIntuitionisticEntails_bigOr` |
| Defs. 3.18–3.21 (L381–398) | `Interpretation.SatisfiesMetaST`, `Interpretation.satisfiesMetaST_iff`, `metaMinimalEntails`, `metaIntuitionisticEntails`, `metaClassicalEntails`, `metaMinimalEntails_nil_iff`, `metaIntuitionisticEntails_nil_iff`, `metaClassicalEntails_nil_iff` |
| Lemma 4.1 (L408–413) | `glivenko_generalized` |
| Commentary after Thm. 4.4 (L485) | `classicalEntails_neg_iff_intuitionisticEntails_neg` |
| Lemma 4.2 (L423–425) | `exists_classicalEntails_not_minimalEntails_dneg` (and two-atom witness `classicalEntails_exFalso_instance`, `not_minimalEntails_dneg_exFalso`) |
| Cor. 4.3 (L427–429) | `exists_set_classicalEntails_not_minimalEntails_dneg` |
| Thm. 4.4 (L467–473) | `stIntuitionisticEntails_iff_classicalEntails` |
| Thm. 4.5 (L490–494) | `classicalEntails_of_stMinimalEntails` |
| Thm. 4.6 (L496–500) | `exists_classicalEntails_not_stMinimalEntails` (and two-atom witness `not_stMinimalEntails_exFalso`) |
| Thm. 4.7 (L511–515) | `not_stMinimalEntails` |
| Metainferential non-triviality (L519–534) | `metaMinimalEntails_self`, `metaMinimalEntails_empty_refl`, `exists_minimal_satisfiesST_atom` |
| Metainferential separation `i` vs. `m` (L539) | `exists_metaIntuitionisticEntails_not_metaMinimalEntails` |
| Thm. 4.8 (L541–590) | `exists_metaClassicalEntails_not_intuitionistic_not_minimal`, `metaClassicalEntails_conj_intro`, `not_metaIntuitionisticEntails_conj_intro`, `not_metaMinimalEntails_conj_intro`, `metaEntails_pairwise_distinct` |
| Paraconsistent comparisons (L595–616) | `stIntuitionisticEntails_explosion`, `not_stMinimalEntails_explosion`, `metaMinimalEntails_falsum_elim`, `metaIntuitionisticEntails_falsum_elim`, `metaClassicalEntails_contradiction_elim`, `not_metaIntuitionisticEntails_contradiction_elim`, `not_metaMinimalEntails_contradiction_elim` |

## Conventions and Modeling Notes

- **Atom type generality**: All definitions and universal results hold for an arbitrary universe-polymorphic atom type `Atom : Type u`. Existential counterexample statements (Lemma 4.2, Corollary 4.3, Theorem 4.8, and pairwise metainferential distinctness) require `[Nonempty Atom]` (strictly weaker than the paper's standing assumption of at least two distinct atoms `a, b`; for empty `Atom`, every formula is built solely from `⊥` and classical, intuitionistic, and minimal consequence collapse). The paper's exact two-atom countermodels on $\neg a \to (a \to b)$, $(\Rightarrow a), (\Rightarrow b) \Rightarrow^* (\Rightarrow a \land b)$, and $(\Rightarrow a), (\Rightarrow \neg a) \Rightarrow^* (\Rightarrow b)$ are also formalized explicitly for any distinct atoms `a ≠ b`.
- **Minor source typesetting clarifications**: In `main.tex`, Definition 3.8(3) writes "if" where "if and only if" is intended and used in the paper's proofs, and the headers of Theorems 4.4 (`main.tex:468`) and 4.6 (`main.tex:497`) print `\vDash_{STM}` on formula-level arguments $(\Gamma, A)$ where `\vDash_{ST}` is intended and used in the corresponding proofs (`main.tex:473, 500`). The formalization implements the intended biconditional semantic clause and inferential consequence relations `\vDash_{ST}^i` / `\vDash_{ST}^m`.
