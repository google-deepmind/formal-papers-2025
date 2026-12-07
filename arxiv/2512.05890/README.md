# Seaweed Algebras with Restricted Part Sizes (`arXiv:2512.05890v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras
with restricted part sizes* (`arXiv:2512.05890v3`), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Seaweed algebras with restricted part sizes*
- **Author(s)**: Kassie Archer, Aaron Geary, Robert P. Laudone
- **Copyright**: Copyright © 2026 Kassie Archer, Aaron Geary, Robert P. Laudone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05890 (`arXiv:2512.05890v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, proposition, lemma, theorem, and worked example in
  `seaweed_algebras_v2.tex` is formalized in
  `namespace Papers.arxiv_2512_05890` and exported from `Papers/arxiv_2512_05890.lean`.
- All proofs compile cleanly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero external axiomatized theorems and zero `sorry`s.
- Canonical shared carriers are used throughout: `Composition n`
  (`Mathlib.Combinatorics.Enumerative.Composition`), `LieSubalgebra` bridged to
  `LieAlgebra.SpecialLinear.seaweed`, `SimpleGraph (Fin n)`, `Equiv.Perm (Fin n)`,
  `MvPowerSeries (Fin 2) ℚ`, and `PowerSeries ℚ`.
- One proof-text discrepancy remaining in `arXiv:2512.05890v3` (in the proof of Theorem 3.2 at
  `seaweed_algebras_v2.tex:585`) is documented with a formal counterexample and proof of the exact
  indecomposable family in [Formalization Notes](#formalization-notes). Open questions in Section 7
  (outside Theorem 7.1) are unproved future-work directions rather than theorems.

## Module Map & Result Correspondence

| Module | Paper Section & Results | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Sec. 1–2: seaweed Lie subalgebra `glSeaweed` (bridged to `LieAlgebra.SpecialLinear.seaweed`), meanders, arc involutions, direct sum, inflation, indecomposability | `glSeaweed`, `comap_sl_glSeaweed`, `Meander`, `Meander.directSum`, `Meander.inflate`, `Meander.IsIndecomposable` |
| `MeanderIndex.lean` | Sec. 1: meander graph, cycle/path components, `ind(M) = 2C + P`, acyclicity, Example 1.1 | `Meander.meanderGraph`, `Meander.meanderIndex`, `Meander.IsAcyclic`, `example_1_1_verification` |
| `GeneratingFunctions.lean` | Sec. 1–2: restricted sets, counts `a_{n,k}^J`, `i_{n,k}^J`, generating functions `A_J(x,y)`, `I_J(x,y)`, `I_J(x)`, `A_J(x)` | `meanderCount`, `indecompCount`, `meanderGF`, `indecompMeanderGF`, `indecompLengthGF`, `meanderLengthGF` |
| `Structure.lean` | Sec. 2: Prop. 2.1 (`\|I_n\| = 3^{n-1}`), Prop. 2.2 (`A = 1/(1-I)`), Prop. 2.3 (inflation scaling), Figure 2 | `card_indecomposableMeanders`, `meanderGF_eq_inv_one_sub_indecompMeanderGF`, `Meander.meanderIndex_inflate`, `fig_inflation_verification`, `meanderGF_scalePartSet` |
| `OddPartsIndex.lean` | Sec. 3 & 6: odd-part parity formula `2 * ind(M) = oddParts(M)` for acyclic meanders | `oddPartsCount`, `two_mul_pathCount_eq_oddPartsCount`, `two_mul_meanderIndex_of_isAcyclic` |
| `ConnectivityWord.lean` | Sec. 2: `m`-connectivity word, single-part words `N_{2k}` and `N_{2k+1}`, line 352 check | `connectivityWord`, `singlePartWord_even`, `singlePartWord_odd`, `line_352_word_check` |
| `ShiftStart.lean` | Sec. 2: Theorem 2.4, Example 2.5 | `shiftStart_cycleCount`, `shiftStart_pathCount`, `shiftStart_meanderIndex`, `example_2_5_verification` |
| `PrefixReplacement.lean` | Sec. 2–4: prefix-replacement counting bijections | `shiftStart_card_filter_unindexed_eq`, `shiftStart_card_filter_eq`, `shiftStart_card_filter_sub_eq` |
| `RestrictedEnum.lean` | Computable enumeration bridge for restricted compositions and meanders | `listPairIndex_eq_meanderIndex`, `meanderCount_eq_enumMeanderCount`, `indecompCount_eq_enumIndecompCount` |
| `AcyclicOneJ.lean` | Sec. 3: Prop. 3.1 (`{1, j}` acyclic iff `j ∈ {2,3,4,5,7}`), Thm. 3.2 (`{1,2}` + `c`-scaling), line 585 witness | `IsAcyclicSet`, `isAcyclicSet_pair_one_iff`, `meanderGF_one_two_eq`, `meanderGF_one_two_scale_eq`, `oneTwoAlternating_four_decomposable` |
| `AcyclicRecursive.lean` | Sec. 3: Lemma 3.3, Example 3.4, Remark 3.5 | `bCount`, `cCount`, `cCount_le_half_eq_sum`, `lemma_3_3_indexed`, `lemma_3_3_unindexed`, `example_3_4_verification` |
| `AcyclicOneJGF.lean` | Sec. 3: Theorems 3.6–3.9 (`{1,3}`, `{1,4}`, `{1,5}`, `{1,7}` + `c`-scaling) | `meanderGF_one_three_eq`, `meanderGF_one_four_eq`, `meanderGF_one_five_eq`, `meanderGF_one_seven_eq` (and `*_scale_eq`) |
| `OtherAcyclicSets.lean` | Sec. 4: Theorem 4.1 (`J ⊆ {1,2,3}` or `J ⊆ {1,3,4}` acyclic) and `{2,4}` non-acyclic remark | `isAcyclicSet_of_subset`, `isAcyclicSet_one_two_three`, `isAcyclicSet_one_three_four`, `not_isAcyclicSet_two_four` |
| `OtherAcyclicPairs.lean` | Sec. 4: Theorems 4.2–4.3 (`{2,3}`, `{3,4}` + `c`-scaling) | `meanderGF_two_three_eq`, `meanderGF_three_four_eq` (and `*_scale_eq`) |
| `OtherAcyclicTriples.lean` | Sec. 4: Theorems 4.4–4.5 (`{1,2,3}`, `{1,3,4}` + `c`-scaling) | `meanderGF_one_two_three_eq`, `meanderGF_one_three_four_eq` (and `*_scale_eq`) |
| `NonAcyclicOneSix.lean` | Sec. 5: Theorem 5.1 (`{1,6}`, `I_{1,6}(x)` & `A_{1,6}(x)` + `c`-scaling) | `cTotalCount_six_three_eq`, `indecompLengthGF_one_six_eq`, `meanderLengthGF_one_six_eq`, `indecompLengthGF_one_six_scale_eq` |
| `NonAcyclicOneTwoNBase.lean` | Sec. 5: definitions, reversal symmetry, and component-peeling invariants for `{1,2,n}` | `meanderOneTwoNGF`, `rOneTwoGF`, `sOneTwoGF`, `peel_one_one_index`, `peel_two_two_index`, `contract_two_two_two_one_index` |
| `NonAcyclicOneTwoN.lean` | Sec. 5: Theorem 5.2 (`{1,2,n}`), Example 5.3 | `rOneTwoGF_eq`, `meanderOneTwoNGF_eq`, `example_5_3_verification` |
| `PermDisplacement.lean` | Sec. 6: permutation displacements, Lemma 6.1, Example 6.2 | `permDisplacement`, `restrictedDispPerms`, `displacement_lemma`, `example_6_2_verification` |
| `PermBijection.lean` | Sec. 6: `\|bar(I)_n\| = (3^{n-1}-1)/2`, Thm. 6.3, Def. 6.4 (`f`), Ex. 6.5, Lem. 6.6, Def. 6.7 (`g`), Ex. 6.8, Lem. 6.9, Thm. 6.10 | `card_upperIndecompMeanders_univ`, `permToMeander`, `meanderToPerm`, `bijection_one_j_threeDisp`, `meanderToPerm_permToMeander`, `permToMeander_meanderToPerm`, `example_6_8_verification` |
| `PermIndexStat.lean` | Sec. 6: Theorem 6.11, Examples 6.12 and 6.13 | `meanderIndex_eq_oddDisplacementCount_div_two_add_one`, `example_6_12_verification`, `example_6_13_verification` |
| `AlternatingSum.lean` | Sec. 7: Theorem 7.1 (alternating sum of `a_{n,k}^{\{1,2\}}` modulo `6`) | `altInv`, `altInv_involutive`, `neg_one_pow_meanderIndex_altInv`, `alternatingSum_one_two` |

## Formalization Notes

Source preprint: Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with
restricted part sizes* (`arXiv:2512.05890v3`, compiled source
`seaweed_algebras_v2.tex`). Six typographical discrepancies that were
present in an earlier version of the preprint (Section 2 connectivity-word example, Section 4
`I_{\{1,3,4\}}` numerator, Section 5 `c_n^3` formula, Theorem 5.2 `R(x,y)` and
`A_{\{1,2,n\}}(x,y)`, Lemma 6.1 shift index, and Definition 6.7 test `= j`) were resolved by the
authors in `arXiv:2512.05890v3`; the Lean formalization matches the updated `v3` statements
directly.

One proof-text discrepancy remains in the compiled `v3` source:

### Section 3, proof of Theorem 3.2 (`seaweed_algebras_v2.tex:585`, `arXiv:2512.05890v3`)

- **Printed text**: Claims that for $n > 2$ the only two indecomposable $\{1, 2\}$-meanders are
  $\frac{1|2|1|2|\cdots}{2|1|2|1|\cdots}$ and $\frac{2|1|2|1|\cdots}{1|2|1|2|\cdots}$.
- **Discrepancy**: For $n = 4$, the meander $\frac{1|2|1}{2|1|1}$ (and its swap) shares the
  partial sum $3 \in PS(\lambda) \cap PS(\mu)$ and is therefore decomposable.
- **Verification & repair**: `Papers.arxiv_2512_05890.oneTwoAlternating_four_decomposable`
  (`AcyclicOneJ.lean`) witnesses the decomposability of $\frac{1|2|1}{2|1|1}$. The two genuine
  indecomposable $\{1, 2\}$-meanders of size $n \ge 3$ are
  $\frac{1|2^{\lfloor (n-1)/2\rfloor}|(1\text{ if }n\text{ even})}{2^{\lfloor n/2\rfloor}|(1\text{ if }n\text{ odd})}$
  and its swap (`restrictedIndecompMeanders_one_two_of_three_le`). The generating-function
  statement of Theorem 3.2 itself holds unchanged (`meanderGF_one_two_eq`).
