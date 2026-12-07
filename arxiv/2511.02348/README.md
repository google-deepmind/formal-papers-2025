# Non-commutative linear logic fragments with sub-context-free complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Yusaku Nishimiya** and **Masaya Taniguchi**, *Non-commutative linear logic fragments with sub-context-free complexity*, `arXiv:2511.02348v1`.

All results are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results Formalized

| Source Item (`nishimiya2025.tex`) | Lean Declaration | Module |
| --- | --- | --- |
| Definition 1 (CFG, right-/left-linear, LCFG, REG) | `ContextFreeGrammar`, `Language.IsContextFree`, `ContextFreeGrammar.IsStrictLinear`, `Language.IsLinear`, `ContextFreeGrammar.IsRightRegular`, `Language.IsRegular` | `Mathlib.Computability.*`, `PaperLib.Computability.ContextFree.LinearGrammar` |
| Definition 2 (Lambek calculus `L`, fragments, Lambek grammar) | `LambekType`, `LambekType.degree`, `LambekType.IsSlashOnly`, `LambekType.IsTp1SlashBackslash`, `LambekType.IsTp1Slash`, `LambekFragment`, `SequentDerives`, `LambekGrammar`, `LambekGrammar.language` | `Papers.arxiv_2511_02348.Defs` |
| Theorem 1 (`Cut-Elim`) | `Papers.arxiv_2511_02348.cut_elim_slashLeft`, `Papers.arxiv_2511_02348.cut_elim_slashBackslashLeft` | `Papers.arxiv_2511_02348.CutElimAndReducibility` |
| Lemma 3 (`lem:uni-reducible`) | `Papers.arxiv_2511_02348.reducibility_slashLeft_iff`, `Papers.arxiv_2511_02348.reducibility_slashLeft_atom_iff` | `Papers.arxiv_2511_02348.CutElimAndReducibility` |
| Proposition 4 (`CFG-Lambek`) | `Papers.arxiv_2511_02348.prop_cfg_equiv_lambek_slashLeft` | `Papers.arxiv_2511_02348.EquivalenceCFG` |
| Proposition 6 (`linear-prop`) | `Papers.arxiv_2511_02348.prop_lcfg_equiv_lambek_tp1_slashBackslashLeft`, `Papers.arxiv_2511_02348.prop_strictLinear_equiv_lambek_tp1_slashBackslashLeft` | `Papers.arxiv_2511_02348.EquivalenceLinear` |
| Corollary 7 (`REG`) | `Papers.arxiv_2511_02348.cor_reg_equiv_lambek_tp1_slashLeft`, `Papers.arxiv_2511_02348.cor_rightRegular_equiv_lambek_tp1_slashLeft` | `Papers.arxiv_2511_02348.EquivalenceReg` |
| Theorem 2 (Main Theorem) | `Papers.arxiv_2511_02348.main_theorem` | `Papers.arxiv_2511_02348.EquivalenceReg` |

## Module Map

- `Papers/arxiv-2511.02348.lean`: Top-level export module.
- `Papers/arxiv-2511.02348/Defs.lean`: Lambek types, degree, connective/degree fragments, sequent derivability `SequentDerives`, and Lambek grammars.
- `Papers/arxiv-2511.02348/CutElimAndReducibility.lean`: Cut admissibility and cut elimination for `L(/→)` and `L(/→, \→)` (Theorem 1), the reducibility condition for `L(/→)` (Lemma 3), and degree-1 reducibility characterizations.
- `Papers/arxiv-2511.02348/EquivalenceCFG.lean`: Direct translations `gnfToLambek` and `lambekToCFG` proving Proposition 4 (`CFG-Lambek`).
- `Papers/arxiv-2511.02348/EquivalenceLinear.lean`: Direct translations `strictLinearToLambek` and `lambekToStrictLinear` proving Proposition 6 (`linear-prop`).
- `Papers/arxiv-2511.02348/EquivalenceReg.lean`: Direct translations `rightRegularToLambek` and `lambekToRightRegular` proving Corollary 7, the joint Theorem 2 (`main_theorem`), and concrete non-vacuity witnesses over `Bool`.

### Supporting Shared Formal Language Modules

- `PaperLib/Computability/ContextFree/GreibachNormalForm.lean`: Strict Chomsky normal form and Greibach 2-normal form / Greibach normal form existence for empty-word-free context-free languages (`Language.IsContextFree.exists_greibachNormalForm_fintype`).
- `PaperLib/Computability/ContextFree/LinearGrammar.lean`: Right-linear, left-linear, strict linear, and general linear context-free grammars, strict linear normal form for empty-word-free linear languages, and equivalence of empty-word-free regular languages with right- and left-regular grammars.

## Notes on Formalization Conventions

- Following the standard finite-grammar convention used throughout the paper's constructions (e.g., finite nonterminal set $N = \overline{f}(V)$ in Proposition 4), `LambekGrammar V` uses a finite primitive type set `Pr` and finite per-symbol type assignments `V → Finset (LambekType Pr)`, and the grammar equivalence theorems assume a finite alphabet `[Finite V]`.
- Empty-word exclusion (`[] ∉ L`) matches the paper's explicit restriction to languages without the empty string $\varepsilon$.

## Source & Attribution

- **Title**: *Non-commutative linear logic fragments with sub-context-free complexity*
- **Author(s)**: Yusaku Nishimiya, Masaya Taniguchi
- **Copyright**: Copyright © 2025 Yusaku Nishimiya, Masaya Taniguchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02348 (`arXiv:2511.02348v1`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
