# Densitometria I. Discrete groups (`arXiv:2511.18064v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Szilárd Gy. Révész** and **Imre Z. Ruzsa**, *Densitometria I. Discrete groups* (`arXiv:2511.18064v1`, `banach-ruzsa-v4.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Densitometria I. Discrete groups*
- **Author(s)**: Szilárd Gy. Révész, Imre Z. Ruzsa
- **Copyright**: Copyright © 2025 Szilárd Gy. Révész, Imre Z. Ruzsa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18064 (`arXiv:2511.18064v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, statements, lemmas, theorems, corollaries, and proved counterexamples in Sections 2–12 of `arXiv:2511.18064v1` (`banach-ruzsa-v4.tex`) are formalized inside `namespace Papers.arxiv_2511_18064` on Mathlib's bounded function space `ℓ^∞(G, ℝ)` (`lp (fun _ : G ↦ ℝ) ∞`) over a discrete commutative group `G` (`[AddCommGroup G]`) and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In Section 12, the open characterization problem (Problems 12.2 and 12.4 / Conjecture 12.3) is represented by the predicate `SatisfiesMensuralShiftCond`, and the sufficiency statement noted in the text (that any sequence of discrete probability measures satisfying `SatisfiesMensuralShiftCond` induces an upper mean and a mensural upper density via `limsup`) is proved in `SatisfiesMensuralShiftCond.isUpperMean_limsup` and `SatisfiesMensuralShiftCond.isMensuralUpperDensity`. Unproved brief remarks/examples omitted from the formalization are Remark 3.8 (Pólya's formula for the upper envelope of asymptotic mean), the asymptotic-density half of Example 9.14 (regularity of the uppermost mean/density is proved in `isRegularUpperMean_uppermostMean`), Example 9.16, the informal infinite-sets remark in Problem 9.5, and the unproved remark at the end of Section 12 (`banach-ruzsa-v4.tex` line 1271) on non-mensurality of the uppermost density.

## Formalization Notes

Two minor typographical adjustments to definitions in `arXiv:2511.18064v1` (`banach-ruzsa-v4.tex`) were made so that the corresponding theorems hold as stated:

1. **Non-strict domination in `IsL1Commarginal` (Definition 4.5 / Theorem 4.9)**: In the source preprint, Definition 4.5 writes the domination condition for $\ell^1$-commarginality with a strict inequality $|F(x, y)| < h(x - y)$ for some $h \in \ell^1(G)$. On an uncountable discrete group $G$, a strict inequality forces $h(g) > 0$ for every $g \in G$, which is impossible for $h \in \ell^1(G)$ (whose support must be countable) and would make $\ell^1$-commarginality fail even to be reflexive. In `Papers/arxiv_2511_18064/Commarginality.lean`, `IsL1Commarginal` uses the non-strict bound `|F (x, y)| ≤ h (x - y)` so that Theorem 4.9 (reflexivity, symmetry, transitivity, linearity, and mean invariance) holds on arbitrary (including uncountable) commutative groups.
2. **Smallest overlap bound in `packingNumber` (Definition 11.1 / Theorem 11.2)**: In the source preprint, Definition 11.1 describes $p(k)$ as the "largest integer" with the property that there exist $t_1, \dots, t_k \in G$ such that every element of $G$ is contained in at most $p(k)$ of the sets $A + t_i$. The proof of Theorem 11.2 ($\lim p(k)/k = d^*(A)$) and the characterization $p(k) = 1$ for pairwise disjoint translates in the proof of Theorem 11.5 clearly require the *smallest* such overlap bound. Accordingly, `packingNumber A k` in `Papers/arxiv_2511_18064/PackingCovering.lean` is defined via `sInf` as the least natural number $p$ admitting $t_1, \dots, t_k \in G$ with $\sum_{i=1}^k \mathbf{1}_{A + t_i}(x) \le p$ for all $x \in G$, under which Theorem 11.2 (`tendsto_packingNumber_div`), complement duality with `coveringNumber` (Theorem 11.4), and Theorem 11.5 hold as stated.
3. **Standing assumptions and Section 9 numbering**: Section 2 of the preprint assumes $G$ is an infinite discrete commutative group; the formalization states results over `[AddCommGroup G]` and adds `[Infinite G]` only where needed (Theorems 6.6, 6.7, 9.7, Lemma 9.9, Corollary 9.10, and Theorem 10.3). All theorem, lemma, definition, and corollary numbers below match the compiled numbering of `banach-ruzsa-v4.tex` (in particular, Problem 9.6 is followed by Theorem 9.7, Definition 9.8, Lemma 9.9, and Corollary 9.10).

## Module Map

| Module | Paper Reference | Key Formalized Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_18064/Defs.lean` | Section 2 (Def 2.1, Statements 2.2 & 2.5, Def 2.7) | `const`, `supVal`, `infVal`, `posPart`, `indicator`, `conjugateMean`, `translate`, `IsUpperMean`, `isUpperMean_of_negativity`, `dyadicAvg`, `isUpperMean_iff_restricted_subtractivity`, `IsLowerMean`, `isLowerMean_iff_isUpperMean_conjugate`, `IsUpperMean.conjugateMean_le` |
| `Papers/arxiv_2511_18064/RestrictedAdditivity.lean` | Section 2 (Remark 2.3 & Example 2.4) | `positivityCounterexampleSeq`, `positivityCounterexampleMean`, `positivityCounterexampleFun`, `positivityCounterexampleMean_const`, `positivityCounterexampleMean_smul`, `positivityCounterexampleMean_add_le`, `positivityCounterexampleMean_add_translate`, `positivityCounterexampleMean_nonneg`, `one_half_le_positivityCounterexampleMean_fun`, `not_isUpperMean_positivityCounterexampleMean` |
| `Papers/arxiv_2511_18064/RestrictedAdditivity.lean` | Section 2 (Theorem 2.6) | `IsUpperMean.general_restricted_additivity_finset`, `translateSeries`, `IsUpperMean.general_restricted_additivity` |
| `Papers/arxiv_2511_18064/MeanEnvelope.lean` | Section 3 (Theorem 3.1) | `IsMedial`, `IsUpperMean.medialSubmodule`, `IsUpperMean.inducedMean`, `IsUpperMean.satisfiesMeanCriteria` |
| `Papers/arxiv_2511_18064/MeanEnvelope.lean` | Section 3 (Defs 3.2 & 3.3, Theorem 3.4) | `IsMeanOn`, `IsFullMean`, `IsUpperMean.exists_fullMean_extension` |
| `Papers/arxiv_2511_18064/MeanEnvelope.lean` | Section 3 (Theorem 3.5) | `SatisfiesMeanCriteria`, `isMeanOn_iff` |
| `Papers/arxiv_2511_18064/MeanEnvelope.lean` | Section 3 (Def 3.6 & Theorem 3.7) | `upperEnvelope`, `lowerEnvelope`, `SatisfiesMeanCriteria.isUpperMean_upperEnvelope`, `SatisfiesMeanCriteria.isLowerMean_lowerEnvelope`, `SatisfiesMeanCriteria.isMedial_upperEnvelope_iff`, `le_upperEnvelope_of_induces` |
| `Papers/arxiv_2511_18064/Tiles.lean` | Section 4 (Lemma 4.4) | `exists_finset_card_add_div_lt` |
| `Papers/arxiv_2511_18064/Tiles.lean` | Section 9 (Def 9.8 & Lemma 9.9) | `IsTileWith`, `IsTile`, `IsTileWith.tileCenter`, `exists_tile_card_gt` |
| `Papers/arxiv_2511_18064/Tiles.lean` | Section 10 (Lemma 10.4) | `exists_tile_card_add_div_lt`, `exists_disjoint_translates_of_finset_family` |
| `Papers/arxiv_2511_18064/Commarginality.lean` | Section 4 (Def 4.1 & Theorem 4.2) | `IsCommarginal`, `IsCommarginal.refl`, `.symm`, `.trans`, `.smul`, `.add` |
| `Papers/arxiv_2511_18064/Commarginality.lean` | Section 4 (Theorem 4.3) | `IsCommarginal.upperMean_eq`, `.lowerMean_eq` |
| `Papers/arxiv_2511_18064/Commarginality.lean` | Section 4 (Defs 4.5 & 4.6, Statements 4.7 & 4.8) | `IsL1Commarginal`, `IsLimitCommarginal`, `IsCommarginal.isL1Commarginal`, `IsL1Commarginal.isLimitCommarginal`, `IsLimitCommarginal.exists_isCommarginal_tendsto`, `isLimitCommarginal_iff_exists_isCommarginal_tendsto` |
| `Papers/arxiv_2511_18064/Commarginality.lean` | Section 4 (Theorem 4.9) | `IsL1Commarginal.trans`, `.upperMean_eq`, `IsLimitCommarginal.trans`, `.upperMean_eq` |
| `Papers/arxiv_2511_18064/UppermostMean.lean` | Section 5 (Theorem 5.1 & Def 5.2) | `IsConvexTranslateComb`, `uppermostMean`, `lowestMean`, `IsAbsolutelyMedial`, `absoluteMean`, `isUpperMean_uppermostMean`, `isLowerMean_lowestMean`, `IsUpperMean.le_uppermostMean`, `IsLowerMean.lowestMean_le` |
| `Papers/arxiv_2511_18064/UppermostMean.lean` | Section 6 (Defs 6.1 & 6.2, Theorem 6.3) | `bAverage`, `expansionPseudomean`, `uppermostMean_eq_expansionPseudomean_of_nonneg`, `uppermostMean_eq_iInf_supVal_bAverage_of_nonneg` |
| `Papers/arxiv_2511_18064/UppermostMean.lean` | Section 6 (Theorem 6.4) | `uppermostMean_eq_iInf_supVal_bAverage`, `lowestMean_eq_iSup_infVal_bAverage` |
| `Papers/arxiv_2511_18064/UppermostMean.lean` | Section 7 (Theorem 7.1) | `expansionPseudomean_eq_min` |
| `Papers/arxiv_2511_18064/PrescribedMeans.lean` | Section 4 (Theorem 4.10) | `forall_isUpperMean_eq_iff_isLimitCommarginal` |
| `Papers/arxiv_2511_18064/PrescribedMeans.lean` | Section 5 (Theorem 5.3) | `isAbsolutelyMedial_iff_isLimitCommarginal_const` |
| `Papers/arxiv_2511_18064/PrescribedMeans.lean` | Section 8 (Theorem 8.1 & Remark 8.2) | `SatisfiesPrescribedExtensionCond`, `SatisfiesPrescribedExtensionCond.exists_fullMean_extension`, `SatisfiesPrescribedExtensionCond.of_isFullMean`, `exists_fullMean_extension_iff` |
| `Papers/arxiv_2511_18064/PrescribedMeans.lean` | Section 8 (Problem 8.3 necessity) | `IsUpperMean.sum_le_sum_of_translate_le` |
| `Papers/arxiv_2511_18064/PrescribedMeans.lean` | Section 8 (Theorem 8.4) | `exists_isFullMean_eq` |
| `Papers/arxiv_2511_18064/PrescribedMeans.lean` | Section 8 (Theorem 8.5) | `forall_isUpperMean_eq_iff_forall_isFullMean_eq`, `forall_isFullMean_eq_iff_isAbsolutelyMedial_sub`, `isAbsolutelyMedial_sub_and_absoluteMean_eq_zero_iff_isLimitCommarginal`, `forall_isFullMean_eq_iff_isLimitCommarginal` |
| `Papers/arxiv_2511_18064/Densities.lean` | Section 9 (Defs 9.1 & 9.2, Statement 9.3, Problem 9.5) | `inducedUpperDensity`, `IsUpperDensity`, `inducedLowerDensity`, `IsLowerDensity`, `IsPerturbation`, `IsUpperMean.inducedUpperDensity_empty`, `.inducedUpperDensity_univ`, `.inducedUpperDensity_mono`, `.inducedUpperDensity_iUnion_disjoint_translates`, `.inducedUpperDensity_union_le`, `.inducedUpperDensity_eq_of_isPerturbation`, `isCommarginal_indicator_singleton_zero_empty_int`, `not_isPerturbation_singleton_zero_empty_int` |
| `Papers/arxiv_2511_18064/Densities.lean` | Section 9 (Theorem 9.7) | `IsUpperMean.apply_eq_sInf_inducedUpperDensity`, `.apply_eq_sInf_inducedUpperDensity_of_nonneg`, `.apply_eq_sInf_inducedUpperDensity_of_mem_Icc` |
| `Papers/arxiv_2511_18064/Densities.lean` | Section 9 (Corollary 9.10) | `IsUpperMean.eq_of_inducedUpperDensity_eq` |
| `Papers/arxiv_2511_18064/Densities.lean` | Section 9 (Defs 9.11, 9.13 & 9.15, Example 9.14 second part) | `upperDensityEnvelope`, `lowerDensityEnvelope`, `SatisfiesMeanCriteria.isUpperDensity_upperDensityEnvelope`, `le_upperDensityEnvelope_of_induces`, `IsRegularUpperMean`, `IsUpperMean.isRegularUpperMean_iff_inducedUpperDensity_eq`, `isRegularUpperMean_uppermostMean`, `IsStronglyRegularUpperMean`, `IsStronglyRegularUpperMean.isRegularUpperMean` |
| `Papers/arxiv_2511_18064/Witnesses.lean` | Section 6 (Def 6.5 & Theorem 6.6) | `IsWitness`, `SatisfiesWitnessRatio`, `isWitness_iff_satisfiesWitnessRatio` |
| `Papers/arxiv_2511_18064/Witnesses.lean` | Section 6 (Theorem 6.7) | `IsFolnerSeq`, `isFolnerSeq_iff_tendsto_supVal_bAverage`, `exists_isFolnerSeq_iff_countable` |
| `Papers/arxiv_2511_18064/Witnesses.lean` | Section 10 (Def 10.1 & Theorem 10.2) | `uppermostDensity`, `lowestDensity`, `bAverage_indicator_apply`, `uppermostDensity_eq_iInf_supVal_bAverage`, `uppermostDensity_eq_expansionPseudomean` |
| `Papers/arxiv_2511_18064/Witnesses.lean` | Section 10 (Theorem 10.3) | `forall_uppermostDensity_eq_iff_isWitness` |
| `Papers/arxiv_2511_18064/Witnesses.lean` | Section 10 (Theorem 10.5) | `IsFolnerSeq.tendsto_uppermostDensity` |
| `Papers/arxiv_2511_18064/PackingCovering.lean` | Section 11 (Def 11.1 & Theorem 11.2) | `packingNumber`, `tendsto_packingNumber_div` |
| `Papers/arxiv_2511_18064/PackingCovering.lean` | Section 11 (Def 11.3 & Theorem 11.4) | `coveringNumber`, `coveringNumber_add_packingNumber_compl`, `tendsto_coveringNumber_div` |
| `Papers/arxiv_2511_18064/PackingCovering.lean` | Section 11 (Theorem 11.5) | `ceil_inv_lowestDensity_sub_le_floor_inv_uppermostDensity`, `uppermostDensity_le_lowestDensity_sub` |
| `Papers/arxiv_2511_18064/PackingCovering.lean` | Section 12 (Def 12.1 & Conjecture 12.3 sufficiency) | `IsDiscreteProbMeasure`, `IsMensuralUpperDensity`, `SatisfiesMensuralShiftCond`, `SatisfiesMensuralShiftCond.isUpperMean_limsup`, `SatisfiesMensuralShiftCond.isMensuralUpperDensity` |
