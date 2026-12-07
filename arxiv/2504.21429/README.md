# Active Learning of Upward-Closed Sets of Words (`arXiv:2504.21429`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Quentin Aristote, *"Active Learning of Upward-Closed Sets of Words"* (`arXiv:2504.21429`, CALCO 2025).

## Source & Attribution

- **Title**: *Active Learning of Upward-Closed Sets of Words*
- **Author(s)**: Quentin Aristote
- **Copyright**: Copyright (c) 2025 Quentin Aristote
- **Source**: https://arxiv.org/abs/2504.21429 (`arXiv:2504.21429`); DOI: https://doi.org/10.4230/LIPIcs.CALCO.2025.16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Correspondence

Every compiled mathematical definition, lemma, proposition, theorem, corollary, and worked example in `main.tex` is formalized under `namespace Papers.arxiv_2504_21429` and exported via `Papers/arxiv_2504_21429.lean`:

| Source label (`main.tex`) | Module | Lean declarations |
| :--- | :--- | :--- |
| Subword WQO, Higman's lemma, bases, `*`-products, regularity (`main.tex:233–303`) | `SubwordOrder.lean` | `Subword`, `PaperSubwordRel`, `Subword.instWellQuasiOrderedLE`, `IsBasis`, `IsMinimalBasis`, `pruneBasis`, `AtomicExpr`, `StarProduct`, `isRegular_of_isUpperSet_subword` |
| `thm:generalized-vj` (`main.tex:275–285`) | `RewritingVJ.lean` | `EffectiveWQO`, `generalizedValkJantzen`, `generalizedValkJantzen_isMinimalBasis` |
| `corollary:generalized-vg-words` — Section 2 rewriting proof (`main.tex:304–309, 351–404`) | `RewritingVJ.lean` | `isIdeal_subword_iff_exists_starProduct`, `complFiniteBasis`, `effectiveWQOSubword`, `generalizedVJWordsByRewriting`, `generalizedVJWordsByRewriting_isMinimalBasis` |
| `def:qo-automaton` (`main.tex:480–504`) | `QOAutomaton.lean` | `QOAutomaton`, `FinDFA`, `QOOrderOn`, `FinQOAutomaton` |
| `lemma:qo-automata-recognize-upwards-closed-languages` (`main.tex:545–559`) | `QOAutomaton.lean` | `QOAutomaton.evalFrom_mono`, `QOAutomaton.accepts_isUpperSet`, `FinQOAutomaton.accepts_isUpperSet` |
| `prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed` (`main.tex:561–617`) | `QOAutomaton.lean` | `decideUpwardClosedM`, `decideUpwardClosedM_spec`, `decideUpwardClosedM_time_le` |
| `lemma:minimal-qo-automata-structure` (`main.tex:625–661`) | `QOAutomaton.lean` | `minimal_qo_automata_structure`, `canonicalMinimalQOAutomaton`, `isMinimal_iff_cslib_isMinimalAutomaton` |
| `thm:qo-automata-active-learning` (`main.tex:678–711`) | `ActiveLearning.lean` | `ClassicalMAT`, `QOMAT`, `lstarLearn`, `lstarLearn_spec`, `classicalMATOfQOMAT`, `qoActiveLearn`, `qoActiveLearn_spec`, `qoActiveLearn_poly_complexity` |
| `thm:generalized-vg-words-automaton` (`main.tex:719–779`) | `ActiveLearningVJ.lean` | `minStrictlyIncPathsToAccept`, `boundaryStarProducts`, `qomatOfStarProductOracle`, `learnMinimalQOAutomatonFromStarOracle`, `learnMinimalQOAutomatonFromStarOracle_spec` |
| `corollary:generalized-vg-words` — Section 4 active-learning proof (`main.tex:716–718, 803–805`) | `ActiveLearningVJ.lean` | `minStrictlyIncPathsToAccept_isBasis`, `minimalBasisWordsViaActiveLearning`, `minimalBasisWordsViaActiveLearning_isMinimalBasis` |
| `lemma:ideals-monoid` (`main.tex:829–867`) | `MonoidQuotients.lean` | `wellQuasiOrderedLE_monoid_of_surjective`, `ideals_monoid_eq_ideals`, `ideals_monoid_eq_starProducts` |
| `thm:generalized-vj-monoids` & WQO quotient remark (`main.tex:874–918`) | `MonoidQuotients.lean` | `wellQuasiOrderedLE_of_monotone_surjective`, `isIdeal_iff_exists_ideal_lowerClosure_image`, `finiteBasisQuotient`, `finiteBasisQuotient_isBasis`, `finiteBasisMonoid`, `finiteBasisMonoid_isBasis` |
| `ex:active-learning-vj` (`main.tex:920–939`) | `MonoidQuotients.lean` | `DiscreteLetter`, `parikh`, `parikhHom`, `vjIdeal`, `starProductToVJBound`, `lowerClosure_parikh_starProduct_eq_vjIdeal`, `isIdeal_natTuple_iff_exists_vjIdeal` |
| `thm:vj` — Valk–Jantzen 1985 via $L^*$ (`main.tex:216–223, 936–939`) | `MonoidQuotients.lean` | `valkJantzen`, `valkJantzen_isMinimalBasis` |
| Figures 1(a)–(b) & non-vacuity witnesses (`main.tex:442–455`) | `Witnesses.lean` | `compactLengthQOAutomaton_spec`, `exampleFig1bQOAutomaton_spec`, `decideUpwardClosedM_negative_witness`, `activeLearning_nonDiscrete_witness`, `valkJantzen_nat2_witness` |

## Upstream Reuse (`Mathlib` & `Cslib`)

- **Mathlib**: `List.SublistForall₂` and `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` (Higman's lemma), `WellQuasiOrderedLE`, `Order.Ideal`/`Order.IsIdeal`, `upperClosure`/`lowerClosure`, `DFA`, `Language`, `Language.toDFA` (Myhill–Nerode), `FinEnum`, `FreeMonoid`, `Multiplicative`, `PNat`, `WithTop`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` (`TimeM ℕ` cost monad for `decideUpwardClosedM_time_le`) and `Cslib.Computability.Languages.MyhillNerode` (`DA.FinAcc.IsMinimalAutomaton`, `DA.FinAcc.unique_minimal`, bridged via `isMinimal_iff_cslib_isMinimalAutomaton`).

## Implementation Notes

- **Angluin's $L^*$ proved unconditionally**: Rather than taking Angluin's 1987 $L^*$ algorithm as an external assumption, `ActiveLearning.lean` proves termination, correctness, minimality, and explicit polynomial membership-query, equivalence-query, and computational work-step bounds (`lstarLearn_spec`) directly under standard Lean axioms, and composes this with the `TimeM`-instrumented `decideUpwardClosedM` to obtain the full polynomial complexity bound in `qoActiveLearn_poly_complexity`.
- **Edge cases handled explicitly in Section 4**: In `thm:generalized-vg-words-automaton` (`main.tex` lines 741 and 766–770), the proof text handles non-empty hypothesis automata and writes $\Sigma_i^*$ for the loop sub-alphabet at state $q_i$. In `ActiveLearningVJ.lean`, `qomatOfStarProductOracle` also explicitly handles the empty-language hypothesis $L(A) = \emptyset$ via `StarProduct.univ` (so the constructed `QOMAT` is total on all minimal quasi-ordered automata), and `loopStarAtoms` emits the empty atom list `[]` (language $\{\varepsilon\} = \emptyset^*$) whenever $\Sigma_i = \emptyset$, matching the paper's non-emptiness condition on starred sub-alphabets `AtomicExpr.star`.
- **Prose remark on $\mathbf{QO}$-enriched functors**: The informal remark at `main.tex` lines 506–543 discussing $\mathbf{QO}$-enriched functors is explicitly deferred by the author ("for the sake of conciseness we do not delve in this") and makes no numbered formal claim; all formal results in the paper rely directly on `def:qo-automaton`.

## Verification

Build and check the entire package with:

```bash
lake build
lake exe module-system Papers.arxiv_2504_21429
lake exe axioms --module Papers.arxiv_2504_21429
lake exe runLinter --no-build
```
