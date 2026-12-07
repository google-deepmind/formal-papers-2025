# Formalization of *"Arndt and Carlitz Compositions"* (`arXiv:2512.12354v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Brian Hopkins, Aram Tangboonduangjit
- **Source**: `ArndtCarlitz.tex` (`arXiv:2512.12354v1`, lines 1–899)
- **Lean root module**: [`Papers.arxiv_2512_12354`](Papers/arxiv_2512_12354/)

## Source & Attribution

- **Title**: *Arndt and Carlitz Compositions*
- **Author(s)**: Brian Hopkins, Aram Tangboonduangjit
- **Copyright**: Copyright © 2025 Brian Hopkins, Aram Tangboonduangjit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12354 (`arXiv:2512.12354v1`); DOI: https://doi.org/10.1016/j.tcs.2026.116156; Theoret. Comput. Sci. 1082 (2026) 116156
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, theorem, generating function, combinatorial bijection, remark, worked
example, figure, and enumeration table in Sections 1–4 of `ArndtCarlitz.tex`
(`arXiv:2512.12354v1`) is formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Four minor
proof/table/caption slips discovered during formalization are documented with compiling Lean
witnesses and repaired formalizations under `## Formalization Notes`.

## Formalization Notes

1. **Forward scan order in Theorem `\label{without-11-bij}` (`ArndtCarlitz.tex:181-186`, `arXiv:2512.12354v1`)**:
   - In the proof of Theorem `\label{without-11-bij}`, the forward map `CA(n) → C_{\widehat{1,1}}(n)`
     is described by iteratively replacing the leftmost odd-indexed triple
     `(c_{2i-1}, c_{2i}, c_{2i+1}) = (a, 1, 1)` by `((a + 2)/2, (a + 2)/2)` when `a` is even (or
     `((a + 1)/2, (a + 1)/2, 1)` when `a` is odd) and rescanning from left to right. When `a` is
     even, replacing a 3-part block by a 2-part block shifts the index parity of all subsequent
     parts by `1`, so later `(a', 1, 1)` occurrences move from odd to even starting positions and
     are skipped.
   - **Lean witness**: `Papers.arxiv_2512_12354.without11_forward_left_scan_counterexample`
     ([`NoAdjOneBijection.lean`](Papers/arxiv_2512_12354/NoAdjOneBijection.lean)) proves that on
     `[2, 1, 1, 2, 2, 1, 1] : CarlitzArndt 10`, one left-to-right step
     (`Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper`) yields `[2, 2, 2, 2, 1, 1]`, which is
     a fixed point for every `m ≥ 1` and fails `Papers.arxiv_2512_12354.NoAdjOneList`.
   - **Repaired formalization**: Processing odd-indexed `(a, 1, 1)` triples from right to left
     (`Papers.arxiv_2512_12354.caToNoAdjOneList`) preserves earlier parities and provides the
     exact two-sided inverse to the left-to-right scan `Papers.arxiv_2512_12354.noAdjOneLeftIter`
     / `Papers.arxiv_2512_12354.noAdjOneToCAList` in
     `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne`.

2. **Typographical entries `141` and `1'41` in Table `\label{qex}` (`ArndtCarlitz.tex:614`, `arXiv:2512.12354v1`)**:
   - The `n = 4` row of Table `\label{qex}` lists `141` and `1'41` in both `Q_{\le 1}(4)` and
     `Q_{\le 2}(4)`, whereas `1 + 4 + 1 = 6 ≠ 4`; the intended parts summing to `4` are `121` and
     `1'21`.
   - **Lean witness & repaired formalization**:
     `Papers.arxiv_2512_12354.upperQ_repaired_table_entries_n4`
     ([`AuxiliaryAlphabetProperties.lean`](Papers/arxiv_2512_12354/AuxiliaryAlphabetProperties.lean)) proves that
     `[.one, .evenSucc 0, .one]` (`121`) and `[.onePrime, .evenSucc 0, .one]` (`1'21`) belong to
     `Papers.arxiv_2512_12354.UpperQComposition 1 4`, whereas `[.one, .evenSucc 1, .one]` (`141`)
     and `[.onePrime, .evenSucc 1, .one]` (`1'41`) have sum `6`.
     `Papers.arxiv_2512_12354.upperQFinset_table_checks` verifies all repaired lists for
     `Q_{\le 1}(n)` and `Q_{\le 2}(n)` (`n = 1..4`).

3. **Pair-replacement formula `((1')^{b-a}, 2^a)` in Theorem `\label{acupperQ}` (`ArndtCarlitz.tex:630`, `arXiv:2512.12354v1`)**:
   - In the `a < b` branch of the forward replacement for `(c_{2i-1}, c_{2i}) = (a, b)`, the proof
     prints `((1')^{b-a}, 2^a)` (`a` copies of `2`) instead of `((1')^{b-a}, 2a)` (a single even
     part `2a`, symmetric to `(1^{a-b}, 2b)` in the `a > b` branch and matching the inverse rule
     `((1')^g, 2h) ↦ (h, g + h)`, Table `\label{tabcaupperQbij}`, and Figure `\label{figcaupper}`).
   - **Lean witness**: `Papers.arxiv_2512_12354.acupperQ_literal_pow_counterexample`
     ([`AuxiliaryBijections.lean`](Papers/arxiv_2512_12354/AuxiliaryBijections.lean)) proves that the literal `2^a` map
     (`Papers.arxiv_2512_12354.upperCAToQListPaper`) sends both `[2, 3]` and `[1, 2, 1, 1]` in
     `Papers.arxiv_2512_12354.UpperCarlitzArndt 1 5` to `[.onePrime, .evenSucc 0, .evenSucc 0]`
     and fails to invert `Papers.arxiv_2512_12354.qToUpperCAList`.
   - **Repaired formalization**: Using `[.evenSucc (a - 1)]` (`2a`) in
     `Papers.arxiv_2512_12354.upperCAToQList` gives the verified bijection
     `Papers.arxiv_2512_12354.upperCarlitzArndtEquivUpperQ`.

4. **Caption of Table `\label{tabqbij}` (`ArndtCarlitz.tex:818`, `arXiv:2512.12354v1`)**:
   - The caption prints the two bijections as `Q^1_{\le 1}(6) ≅ Q_{\le 1}(6)` and
     `Q^e_{\le 1}(6) ∪ 2Q_{\le 2}(2) ≅ 2Q_{\le 1}(4)` rather than `Q^1_{\le 1}(6) ≅ Q_{\le 1}(5)` and
     `Q^e_{\le 1}(6) ∪ 2Q_{\le 1}(2) ≅ 2Q_{\le 1}(4)` (while the table column headers print
     `Q_{\le 1}(5)` and `2Q_{\le 1}(2)`).
   - **Lean witness & repaired formalization**:
     `Papers.arxiv_2512_12354.upperQLastOne_six_not_equiv_upperQ_six`
     ([`UpperQRecurrence.lean`](Papers/arxiv_2512_12354/UpperQRecurrence.lean)) proves
     `IsEmpty (UpperQLastOne 1 6 ≃ UpperQComposition 1 6)` since
     `|Q^1_{\le 1}(6)| = 12 ≠ 20 = |Q_{\le 1}(6)|`, while
     `Papers.arxiv_2512_12354.upperQ_tabqbij_checks` verifies
     `upperQCount 1 5 = 12 = upperQLastOneCount 1 6` and all 24 bijection pairs under the repaired
     targets.

5. **Section 3 closing remark on final part `≥ k` (`ArndtCarlitz.tex:386-388`, `arXiv:2512.12354v1`)**:
   - The remark states without proof that requiring odd-length compositions in `CA_{\ge k}(n)` to
     have final part `≥ k` changes the initial values without altering the recurrence of Theorem
     `\label{gek}`. `Papers.arxiv_2512_12354.caLowerLastGeCount_rec_of_le` and
     `Papers.arxiv_2512_12354.caLowerLastGeCount_two_initial_discrepancy`
     ([`LowerGeneratingFunctions.lean`](Papers/arxiv_2512_12354/LowerGeneratingFunctions.lean)) provide the full formal
     proof and an explicit `k = 2, n = 4` initial-value witness (`3 ≠ 4`).

## Section-to-Module Mapping

| Source section & labels | Module | Main formalized results |
| :--- | :--- | :--- |
| Sections 1–4 core definitions (`\label{cadef}`, `C_{\widehat{1,1}}`, Section 3 remark variant) | [`Compositions.lean`](Papers/arxiv_2512_12354/Compositions.lean) | `IsCarlitzArndt`, `CarlitzArndt`, `IsNoAdjOne`, `NoAdjOneComposition`, `IsLowerCarlitzArndt`, `LowerCarlitzArndt`, `IsLowerCarlitzArndtLastGe`, `IsUpperCarlitzArndt`, `UpperCarlitzArndt` |
| Structural inclusions, initial counts of `\label{gek}` and `\label{lek}`, Tables `\label{tabca}`, `\label{tabcaupperex}` | [`CompositionTables.lean`](Papers/arxiv_2512_12354/CompositionTables.lean) | `IsLowerCarlitzArndt.mono`, `carlitzArndtEquivLowerOne`, `caLowerCount_zero_left`, `IsUpperCarlitzArndt.mono`, `caLowerCount_eq_one_of_le`, `caLowerCount_add_two`, `caUpperCount_eq_two_pow_of_le`, `caUpperCount_add_three`, table checks |
| Sections 3–4 auxiliary alphabets (`P_{\ge k}`, `Q_{\le k}`), run-length encoding, Tables `\label{pex}`, `\label{qex}` | [`AuxiliaryAlphabets.lean`](Papers/arxiv_2512_12354/AuxiliaryAlphabets.lean), [`RunLengthEncoding.lean`](Papers/arxiv_2512_12354/RunLengthEncoding.lean), [`AuxiliaryAlphabetProperties.lean`](Papers/arxiv_2512_12354/AuxiliaryAlphabetProperties.lean) | `runLengthEncode`, `PellPart`, `PellComposition`, `IsLowerPell`, `LowerPellComposition`, `EvenOnePart`, `EvenOneComposition`, `IsUpperQ`, `UpperQComposition`, `lowerPellFinset_table_checks`, `upperQFinset_table_checks`, `upperQ_repaired_table_entries_n4` |
| Pairwise generating functions, Section 2 gf, Section 3 `\label{gflower}`, `\eqref{gflowerpair}`, Section 3 remark, Section 4 `\label{gfupper}`, Tables `\label{tabgek}`, `\label{tablek}` | [`PairwiseGeneratingFunctions.lean`](Papers/arxiv_2512_12354/PairwiseGeneratingFunctions.lean), [`LowerGeneratingFunctions.lean`](Papers/arxiv_2512_12354/LowerGeneratingFunctions.lean), [`GeneratingFunctions.lean`](Papers/arxiv_2512_12354/GeneratingFunctions.lean) | `posPairCount`, `one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffGe`, `coe_caLowerDenomPoly_mul_mk_caLowerCount`, `caCount_gf_mul`, `caLowerCount_rec_gf`, `caLowerLastGeCount_rec_of_le`, `caLowerLastGeCount_two_initial_discrepancy`, `coe_caUpperDenomPoly_mul_mk_caUpperCount`, `coe_caUpperSumDenomPoly_mul_mk_caUpperCount`, `caUpperCount_rec_sum`, `caLowerCount_tabgek`, `caUpperCount_tablek` |
| Section 3 `\label{aclowerP}`, Table `\label{tabcagreaterPbij}`, Figure `\label{figcagreater}`, Section 4 `\label{acupperQ}`, Table `\label{tabcaupperQbij}`, Figure `\label{figcaupper}` | [`LowerPellBijection.lean`](Papers/arxiv_2512_12354/LowerPellBijection.lean), [`AuxiliaryBijections.lean`](Papers/arxiv_2512_12354/AuxiliaryBijections.lean) | `lowerCarlitzArndtEquivLowerPell`, `caLowerCount_eq_lowerPellCount`, `lowerPell_tabcagreaterPbij_checks`, `lowerPell_figcagreater_check`, `upperCarlitzArndtEquivUpperQ`, `caUpperCount_eq_upperQCount`, `upperQ_tabcaupperQbij_checks`, `upperQ_figcaupper_check`, `acupperQ_literal_pow_counterexample` |
| Section 2 `\label{without-11-bij}`, `n = 10` example, Table `\label{tabcano11bij}` | [`NoAdjOneMaps.lean`](Papers/arxiv_2512_12354/NoAdjOneMaps.lean), [`NoAdjOneBijection.lean`](Papers/arxiv_2512_12354/NoAdjOneBijection.lean) | `noAdjOneLeftIter`, `noAdjOneToCAList`, `caToNoAdjOneList`, `carlitzArndtEquivNoAdjOne`, `caCount_eq_noAdjOneCount`, `noAdjOne_allTwos_example`, `carlitzArndt_noAdjOne_table_n8`, `without11_forward_left_scan_counterexample` |
| Section 2 `\label{k=1}`, `\eqref{k=1odd}`, `\eqref{k=1even}`, Table `\label{tabcabij}`, Section 3 `\label{gek}`, `\eqref{gekodd}`, `\eqref{gekeven}`, Table `\label{tabgekbij2}` | [`LowerRecurrenceMaps.lean`](Papers/arxiv_2512_12354/LowerRecurrenceMaps.lean), [`LowerRecurrenceEval.lean`](Papers/arxiv_2512_12354/LowerRecurrenceEval.lean), [`RecurrenceBijections.lean`](Papers/arxiv_2512_12354/RecurrenceBijections.lean) | `carlitzArndtOddEquiv`, `carlitzArndtEvenEquiv`, `carlitzArndtEquivPredSum`, `caCount_rec`, `carlitzArndtBij_table_n6`, `lowerCarlitzArndtOddEquiv`, `lowerCarlitzArndtEvenSumEquiv`, `lowerCarlitzArndtSumEquiv`, `caLowerCount_gek_of_bij`, `lowerCarlitzArndtBij_table_k3_n10` |
| Section 4 `\label{lek}`, `\eqref{last1}`, `\eqref{laste}`, Table `\label{tabqbij}` | [`UpperQLastEvenMap.lean`](Papers/arxiv_2512_12354/UpperQLastEvenMap.lean), [`UpperQRecurrence.lean`](Papers/arxiv_2512_12354/UpperQRecurrence.lean) | `upperQLastOneEquiv`, `upperQLastEvenSumEquiv`, `upperQEquivRecurrence`, `caUpperCount_lek_of_bij`, `upperQ_tabqbij_checks`, `upperQLastOne_six_not_equiv_upperQ_six` |
| Section 3 closing remarks | [`ComposedBijections.lean`](Papers/arxiv_2512_12354/ComposedBijections.lean) | `noAdjOneEquivLowerOne`, `noAdjOneEquivLowerPellOne`, `noAdjOneEquivLowerPellOne_examples`, `lowerPellSumEquiv`, `lowerPellCount_gek` |
