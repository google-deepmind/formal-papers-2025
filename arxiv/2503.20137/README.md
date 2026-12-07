# New Constructions of MDS Symbol-Pair Codes via Simple-Root Cyclic Codes (`arXiv:2503.20137v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rongxing Qiu and Weijun Fang, *"New constructions of MDS symbol-pair codes via simple-root cyclic codes"*, `arXiv:2503.20137v1` (`MDS_symbol-pair_codes.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

This file records mathematical discrepancies observed while formalizing Rongxing Qiu and Weijun Fang, *"New constructions of MDS symbol-pair codes via simple-root cyclic codes"* (`arXiv:2503.20137v1`, `MDS_symbol-pair_codes.tex`).

### 1. Theorem 3: Base Case `q = 3` (`n = 8`) Fails `d_P = 9` and Symbol-Pair MDS Optimality

- **Source location**: `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`), Section 3.3, Theorem 3, lines 1292–1307 (also Table 1, line 247; Section 1, line 271; and Section 4, third bullet, line 1318).
- **Statement in source**: Theorem 3 assumes only that `q` is an odd prime power (`n = 2q + 2`) and concludes that the cyclic code `C` with generator polynomial `g(x) = m_{ξ⁻¹}(x) m_{ξ⁰}(x) m_{ξ¹}(x) m_{ξ²}(x)` is an `(n = 2q + 2, d_P = 9)_q` MDS symbol-pair code. In particular, the first paragraph of the proof (`MDS_symbol-pair_codes.tex:1297`) states: *"When q=3, then C is a [8,1,8] repetition code. It is clear that d_P(C) ≥ 9. On the other hand, the Singleton-type bound (Eq. (1)) implies that d_P ≤ 9. Thus d_P = 9 and C is an MDS symbol-pair code."*
- **Note**:
  1. For any code `C` of length `n`, every codeword has at most `n` overlapping symbol pairs (`TauCeti.bSymbolWeight 2 w ≤ n`), so `TauCeti.bSymbolMinDist 2 C ≤ n` whenever `C` has at least two codewords (`TauCeti.bSymbolMinDist_le_card`). When `q = 3`, the code length is `n = 2(3) + 2 = 8`, so `d_P(C) ≤ 8` and `d_P(C) = 9` is impossible. (For a `[8, 1, 8]` linear code, `dim C + d_P(C) = 1 + 8 = 9 < 10 = n + 2`, so the code does not meet the symbol-pair Singleton bound; in addition, the generator polynomial `g(x) = (x^8 - 1)/(x + 1)` over `𝔽_3` generates the alternating-sign `[8, 1, 8]` code rather than the constant `[8, 1, 8]` repetition code, though any `[8, 1, 8]` code has `d_P = 8`.)
  2. In the case `q = 3`, the second sentence of the proof only shows `d_P(C) ≤ n - k + 2 = 8 - 1 + 2 = 9` via Eq. (1) (`MDS_symbol-pair_codes.tex:192`), leaving the strict inequality `d_P(C) ≤ 8 < 9` unnoticed.
- **Lean counterexamples** (`Papers/arxiv_2503_20137/ConstructionThreeMain.lean`):
  - `Papers.arxiv_2503_20137.constr3_card_three_bSymbolMinDist_eq_eight`: for every finite field `F` of cardinality `3` and primitive `8`-th root of unity `ξ` over `F`, `constrThreeCode F hq_odd hξ` satisfies `Module.finrank F C = 1`, `(C : Set (Fin 8 → F)).hammingMinDist = 8`, and `TauCeti.bSymbolMinDist 2 (C : Set (Fin 8 → F)) = 8` (rather than `9`).
  - `Papers.arxiv_2503_20137.constr3_card_three_not_isBSymbolMDS`: under the same hypotheses, `¬ InformationTheory.IsBSymbolMDS 2 C` and `¬ IsNonlinearBSymbolMDS 2 (C : Set (Fin 8 → F))`.
  - `Papers.arxiv_2503_20137.exists_constrThree_zmod_three_counterexample`: exhibits an explicit `TauCeti.LinearCode (ZMod 3) (Fin 8)` witness realizing all of these properties.
- **Amended statement** (`Papers/arxiv_2503_20137/ConstructionThreeMain.lean`):
  - Adding the hypothesis `3 < Fintype.card F` (`q > 3`, i.e., `q ≥ 5` odd), the second case of the paper's proof goes through verbatim: `thm_constrThree_mds`, `exists_constrThree_mds`, and `exists_constrThree_mds_zmod_five` prove unconditionally that for every odd prime power `q > 3`, `constrThreeCode` is a cyclic `[2q + 2, 2q - 5, 6]_q` linear and nonlinear MDS symbol-pair code with `d_P = 9`.

## Source & Attribution

- **Title**: *New constructions of MDS symbol-pair codes via simple-root cyclic codes*
- **Author(s)**: Rongxing Qiu, Weijun Fang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.20137 (`arXiv:2503.20137v1`); arXiv cs.IT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete coverage**: All formalizable definitions, lemmas, propositions, and theorems in Sections 1–3 of `arXiv:2503.20137v1` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a self-contained proof of the external cyclic-code MDS characterization of Kai et al. (2024, Theorem 3.14) used in Lemma 9 (`constr2_aux_mds`).
- **Theorem 3 (`q > 3` repair and `q = 3` counterexample)**: Theorem 3 is stated in the preprint for every odd prime power `q`, including an explicit argument claiming `d_P = 9` when `q = 3` (`n = 8`). Because `bSymbolMinDist 2 C ≤ n` for any code of length `n`, at `q = 3` (`n = 8`) the code is a cyclic `[8, 1, 8]` linear code with `bSymbolMinDist 2 C = 8 ≠ 9` and is neither linear nor nonlinear MDS in the symbol-pair metric. The formalization proves Theorem 3 for every odd prime power `q > 3` (`thm_constrThree_mds`, `exists_constrThree_mds`) and provides compiling counterexamples at `q = 3` (`constr3_card_three_bSymbolMinDist_eq_eight`, `constr3_card_three_not_isBSymbolMDS`, `exists_constrThree_zmod_three_counterexample`). See `## Formalization Notes`.

## Canonical Carriers & Reusable Infrastructure

All paper constructions and theorems are stated on canonical coding-theory types:

- `TauCeti.LinearCode`, `Set.hammingMinDist`, `Submodule.euclideanDual`, `TauCeti.IsMDS`
- `TauCeti.IsCyclicCode`, `TauCeti.cyclicShiftEquiv`, `TauCeti.cyclicCodeOfGenPoly`, `TauCeti.codewordToPoly`, `TauCeti.polyToCodeword`, `TauCeti.IsConstacyclicCode`, `TauCeti.constacyclicShiftEquiv`
- `TauCeti.bSymbolRead`, `TauCeti.bSymbolWeight`, `TauCeti.bSymbolDist`, `TauCeti.bSymbolMinDist` (`PaperLib/InformationTheory/Coding/BSymbol.lean`)
- `InformationTheory.IsBSymbolMDS` (`PaperLib/InformationTheory/Coding/BSymbolSingleton.lean`), `Papers.arxiv_2503_20137.IsNonlinearBSymbolMDS` (`Papers/arxiv_2503_20137/Defs.lean`)
- `InformationTheory.plotkinDiffJoin`, `InformationTheory.euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq` (`PaperLib/InformationTheory/Coding/ConstacyclicBounds.lean`)

## Section-to-Module Mapping

| Source Section / Result | Module | Key Declarations |
| --- | --- | --- |
| Symbol-pair Singleton bound | `PaperLib/InformationTheory/Coding/BSymbolSingleton.lean`, `Papers/arxiv_2503_20137/Defs.lean` | `InformationTheory.IsBSymbolMDS`, `IsNonlinearBSymbolMDS`, `singleton_type_bound_card`, `singleton_type_bound_finrank` |
| Constacyclic duals & Plotkin-difference join | `PaperLib/InformationTheory/Coding/ConstacyclicBounds.lean` | `InformationTheory.plotkinDiffJoin`, `InformationTheory.euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq` |
| Section 2.1–2.2 (Lemmas 1–4, CRT decomposition) | `Papers/arxiv_2503_20137/Defs.lean` | `lem_bch_bound`, `lem_ht_bound`, `lem_chen2017`, `lem_decomposition`, `lem_decomposition_two` |
| Pair-weight block-run shift classification (`d_P ∈ {6, 7, 8}`) | `Papers/arxiv_2503_20137/RunClassification.lean` | `IsOneRunForm`, `IsTwoRunForm`, `IsThreeRunForm`, `pairWeight_eq_{six,seven,eight}_shift_cases`, `not_isOneRunForm_of_mem_cyclicCodeOfGenPoly` |
| Section 3.1 (`n = 4q + 4`, `q ≡ 1 (mod 4)`, `d_P = 7`; Lemmas 5–7, Thm 1) | `Papers/arxiv_2503_20137/ConstructionOne.lean` | `constr1_hammingDistance`, `constr1_no_three_one_run`, `constr1_no_two_two_run`, `thm_constrOne_mds`, `exists_constrOne_mds`, `exists_constrOne_mds_zmod_five` |
| Section 3.2 (`n = 4q - 4`, `q ≡ 3 (mod 4)`, `d_P = 8`; Lemmas 8–12, Thm 2) | `Papers/arxiv_2503_20137/ConstructionTwoPrelim.lean`, `Papers/arxiv_2503_20137/ConstructionTwo.lean` | `constr2_hammingDistance_eq_six`, `constr2_hammingDistance_eq_four`, `constr2_aux_mds`, `constr2_no_four_one_run`, `constr2_no_three_two_run`, `constr2_no_two_one_one_run`, `thm_constrTwo_mds`, `exists_constrTwo_mds`, `exists_constrTwo_mds_zmod_three`, `exists_constrTwo_mds_zmod_seven` |
| Section 3.3 setup & Lemma 13 (`[2q + 2, 2q - 5, 6]` for `q > 3`) | `Papers/arxiv_2503_20137/ConstructionThreePrelim.lean` | `constrThreeCode`, `finrank_constrThreeCode`, `constrThreeCode_eq_plotkinDiffJoin`, `constr3_hammingDistance_eq_eight`, `constr3_hammingDistance_eq_six` |
| Section 3.3 Lemmas 14–15 (dual `C₂^⊥` generator & `(5, r, 1)` exclusion) | `Papers/arxiv_2503_20137/ConstructionThreeDual.lean` | `constrThreeDualGenPoly`, `euclideanDual_constrThreeSubcodeTwo`, `dualTestWordOne`, `dualTestWordTwo`, `constr3_no_five_one_run` |
| Section 3.3 Lemma 16 (`(4, r, 2)` exclusion) | `Papers/arxiv_2503_20137/ConstructionThreeLemma16.lean` | `constr3_no_four_two_run` |
| Section 3.3 Lemma 17, Theorem 3 (`q > 3`), and `q = 3` counterexamples | `Papers/arxiv_2503_20137/ConstructionThreeMain.lean` | `constr3_no_three_three_run`, `thm_constrThree_mds`, `exists_constrThree_mds`, `exists_constrThree_mds_zmod_five`, `constr3_card_three_bSymbolMinDist_eq_eight`, `constr3_card_three_not_isBSymbolMDS`, `exists_constrThree_zmod_three_counterexample` |
