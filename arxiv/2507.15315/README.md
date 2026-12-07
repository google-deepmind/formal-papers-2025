# On Repetitive Finite Automata with Translucent Words

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of František Mráz and Friedrich Otto,
*On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315v1`,
DOI `10.4204/EPTCS.422.5`).

All 27 compiled definitions, lemmas, propositions, claims, theorems, and corollaries of
`main.tex` are formalized and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2507_15315` and re-exported through `Papers/arxiv_2507_15315.lean`.

## Source & Attribution

- **Title**: *On Repetitive Finite Automata with Translucent Words*
- **Author(s)**: František Mráz, Friedrich Otto
- **Copyright**: Copyright © 2025 František Mráz, Friedrich Otto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15315v1 (`arXiv:2507.15315v1`); DOI: https://doi.org/10.4204/EPTCS.422.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2507_15315.lean` | Package entry point re-exporting all eleven submodules |
| `Papers/arxiv_2507_15315/Defs.lean` | `RNFAwtw`, `SentinelAction`, determinism, non-repetitivity, cardinality/length restrictions, `NFAwtl`/`DFAwtl`, computation steps, Lemma 2, language classes, Parikh images, semilinearity, boundedness, and benchmark languages |
| `Papers/arxiv_2507_15315/ReadAll.lean` | Complete-consumption normal forms (Lemma 4, Lemma 11) and the sentinel-append counterexample (`main.tex:454-460`) |
| `Papers/arxiv_2507_15315/Semilinear.lean` | Letter-equivalent regular sublanguage (Proposition 5), Parikh's theorem for regular languages and semilinearity (Corollary 6), `L_lin ∉ L(NFAwtw)` (Proposition 7), `L_{2lin} ∉ L(NFAwtw)`, `L_{eq2} ∈ L(DFAwtl)`, and `L_∨ ∈ L(NFAwtl)` |
| `Papers/arxiv_2507_15315/KnownResults.lean` | `L₁ = φ(D₁) ∈ L(DFAwtw) \ L(NFAwtl)` (Lemma 3) |
| `Papers/arxiv_2507_15315/RepetitiveExamples.lean` | Explicit 8-state `RDFAwtw` (`automaton2Lin`) for `L_{2lin}` (Lemma 12), explicit 11-state `RDFAwtw` (`automaton2Lin1`) for `L_{2lin1}` (Lemma 13), and disjoint-union `RNFAwtw` for `L_lin` (Corollary 14) |
| `Papers/arxiv_2507_15315/NonSemilinear.lean` | 9-state `RDFAwtw` `A_ex` accepting `L_ex = {(ab)^{2^n} | n ≥ 1}`, Claims 1–3, non-semilinearity (Theorem 15, Corollary 16), and proper inclusions `L(DFAwtw) ⊂ L(RDFAwtw)` and `L(NFAwtw) ⊂ L(RNFAwtw)` (Corollary 17) |
| `Papers/arxiv_2507_15315/Separation.lean` | Separation proof `L_∨ ∉ L(RDFAwtw)` (Theorem 18), `L_∨ ∉ L(DFAwtw)` (Theorem 8), `L(DFAwtw) ⊂ L(NFAwtw)` (Corollary 9), and `L(RDFAwtw) ⊂ L(RNFAwtw)` (Corollary 19) |
| `Papers/arxiv_2507_15315/EncodedRDFAwtw.lean` | `Primcodable` finite `RDFAwtw` descriptions (`RawRDFAwtw`, `FinRDFAwtw`, `FinRDFAwtwPair`) and empty-language `RDFAwtw` |
| `Papers/arxiv_2507_15315/EncodedPCP.lean` | Primitive recursive reductions from binary PCP (`pcpToFinRDFAwtw`, `pcpToFinRDFAwtwReg`, `pcpToFinRDFAwtwBounded`) |
| `Papers/arxiv_2507_15315/PCPReduction.lean` | Soundness and completeness of the PCP-to-`RDFAwtw` reduction `A_{(f,g)}` (`main.tex:827-896`) |
| `Papers/arxiv_2507_15315/Undecidability.lean` | Undecidability of emptiness (Theorem 20), finiteness (Corollary 21), inclusion & equivalence (Corollary 22), regularity (Corollary 23), and boundedness (Corollary 24) for `RDFAwtw`s, plus non-vacuity witnesses |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2507_15315`.

| Paper Item | Source (`main.tex`) | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Definition 1 | `L274-325` | `RNFAwtw`, `RNFAwtw.IsNonRepetitive`, `RNFAwtw.IsDeterministic`, `RNFAwtw.Step`, `RNFAwtw.language`, `ClassNFAwtw`, `ClassDFAwtw` | `Defs.lean` |
| Lemma 2 | `L334-338` | `RNFAwtw.step_append` | `Defs.lean` |
| Lemma 3 | `L347-349` | `lemL1` (via `automatonL1`, `langL1_mem_classDFAwtw`, `semiDyck_iff_exists_dyckWord`) | `KnownResults.lean` |
| Lemma 4 | `L356-359` | `lemReadAll` (via `readAllNFAwtw`) | `ReadAll.lean` |
| Proposition 5 | `L365-369` | `propRegSubLang` (via `regularSubNFA`) | `Semilinear.lean` |
| Corollary 6 | `L375-378` | `corSemiLin` (via `isSemilinearLanguage_of_isRegular`) | `Semilinear.lean` |
| Proposition 7 | `L384-386` | `propLlin` (`n ≥ 0`), `propLlin_pos` (`n ≥ 1`), `langEq2_mem_classDFAwtl` | `Semilinear.lean` |
| Theorem 8 | `L402-404` | `thmLvee`, `langVee_mem_classNFAwtl` | `Separation.lean`, `Semilinear.lean` |
| Corollary 9 | `L408-410` | `corDFAwtwInNFAwtw` | `Separation.lean` |
| Definition 10 | `L417-443` | `RNFAwtw`, `RNFAwtw.IsCardRestricted`, `RNFAwtw.IsLenRestricted`, `ClassRNFAwtw`, `ClassRDFAwtw` | `Defs.lean` |
| Lemma 11 | `L449-452` | `lemReadAllRNFA` (via `readAllRNFAwtw`), `sentinel_append_counterexample` (`L454-460`) | `ReadAll.lean` |
| Lemma 12 | `L471-473` | `propL2lin` (via `automaton2Lin`), `lang2Lin_notMem_classNFAwtw` (`L503-508`) | `RepetitiveExamples.lean`, `Semilinear.lean` |
| Lemma 13 | `L492-494` | `propL2n1lin` (via `automaton2Lin1`) | `RepetitiveExamples.lean` |
| Corollary 14 | `L499-501` | `corLin` | `RepetitiveExamples.lean` |
| Theorem 15 | `L515-518` | `thmNonSemiLin` (via `automatonEx`, `automatonEx_language`, `not_isSemilinearLanguage_langEx`) | `NonSemilinear.lean` |
| Claim 1 | `L544` | `claim1_abab_mem` | `NonSemilinear.lean` |
| Claim 2 | `L561` | `claim2_halving` | `NonSemilinear.lean` |
| Claim 3 | `L607` | `claim3_odd_notMem` | `NonSemilinear.lean` |
| Corollary 16 | `L633-636` | `corNonSemiLin` | `NonSemilinear.lean` |
| Corollary 17 | `L640-644` | `corInclRDFA` | `NonSemilinear.lean` |
| Theorem 18 | `L656-658` | `thmLveeNotInRDFAwtw` | `Separation.lean` |
| Corollary 19 | `L799-801` | `corSepRDFAwtwFromRNFAwtw` | `Separation.lean` |
| Theorem 20 | `L824-826` | `thmUndec` (`¬ ComputablePred IsEmptyRDFAwtw`) | `Undecidability.lean` |
| Corollary 21 | `L899-901` | `corUndec2` (`¬ ComputablePred IsFiniteRDFAwtw`) | `Undecidability.lean` |
| Corollary 22 | `L906-908` | `corUndec3` (`¬ ComputablePred IsSubsetRDFAwtw ∧ ¬ ComputablePred IsEquivRDFAwtw`) | `Undecidability.lean` |
| Corollary 23 | `L932-934` | `corUndec4` (`¬ ComputablePred IsRegularRDFAwtw`) | `Undecidability.lean` |
| Corollary 24 | `L945-947` | `corUndec5` (`¬ ComputablePred IsBoundedRDFAwtw`) | `Undecidability.lean` |

## Upstream Reuse

The formalization builds directly on canonical upstream types and theorems:

- **Mathlib**: `Language`, `Language.kstar`, `DFA`, `NFA`, `Language.IsRegular`,
  `RegularExpression`, `DyckWord` (`semiDyck_iff_exists_dyckWord`), `IsSemilinearSet`
  (`Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs`), `Primcodable`, `Primrec`,
  `ComputablePred`, and many-one reducibility `≤₀` (`Mathlib.Computability.Reduce`).
- **Cslib**: `Cslib.Language.IsRegular.iff_regex` and `Cslib.Language.IsRegular.zero`
  (`Cslib.Computability.Languages.RegularLanguage`).
- **CslibFrontier**: `Cslib.PostCorrespondence.Domino`, `Solvable`, `tops`, `bottoms`, and
  `not_computablePred_solvable_bool`
  (`CslibFrontier.Computability.PostCorrespondence.{Basic,Undecidable}`).

## Implementation Notes

- **Linear language conventions**: The source paper writes $L_{\rm lin} = \{a^n b^n \mid n \ge 0\}$
  in Section 1 (`main.tex:382`) and $L_{\rm lin} = \{a^n b^n \mid n \ge 1\}$ in Section 2
  (`main.tex:463, 500`). Both variants are formalized (`langLinZero` and `langLin`), with
  non-membership in `ClassNFAwtw BinChar` proved for both (`propLlin`, `propLlin_pos`) and
  membership of `langLin` in `ClassRNFAwtw BinChar` proved in `corLin`.
- **Finite `RDFAwtw` computability model**: Decision problems in Section 4 are stated on the
  `Primcodable` type `FinRDFAwtw` of valid finite `RDFAwtw` descriptions (and `FinRDFAwtwPair`
  for same-alphabet pairs), with all reductions proved primitive recursive (`Primrec`) from
  binary PCP (`List (Domino Bool)`). In Corollary 23, `pcpToFinRDFAwtwReg` explicitly handles
  instances containing an empty domino `(ε, ε)` by mapping them to a fixed non-regular `RDFAwtw`
  instance, yielding an unconditional many-one reduction over all binary PCP instances.
- **Claim 3 strengthening**: `claim3_odd_notMem` is proved for all `n : ℕ` (including `n = 0`,
  matching the `ab ∉ L(A_ex)` observation at `main.tex:602`), avoiding an unused `1 ≤ n`
  hypothesis.
