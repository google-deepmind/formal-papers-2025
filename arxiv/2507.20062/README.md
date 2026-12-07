# Type R $\lambda$-Permutation Approach to Velleman's Open Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Type R $\lambda$-Permutation Approach to Velleman's Open Problem*
(`arXiv:2507.20062v2`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero external axiom assumptions.

## Source & Attribution

- **Title**: *Type R $\lambda$-Permutation Approach to Velleman's Open Problem*
- **Author(s)**: Polymath Jr. 2020 Collaboration: Hadi Hammoud (American University of Beirut),
  Andrew D Harsh (Swarthmore College), Antonio Marino (Carleton College), Assaf Marzan (Hebrew
  University of Jerusalem), Daniil Nikolievich Shaposhnikov (San Francisco State University), Kealan
  Vasquez (Ave Maria University), Hui Xiao (Oklahoma State University); mentor Yunus Zeytuncu
  (University of Michigan–Dearborn)
- **Copyright**: Copyright © 2025 Polymath Jr. 2020 Collaboration, Hadi Hammoud, Andrew D Harsh,
  Antonio Marino, Assaf Marzan, Daniil Nikolievich Shaposhnikov, Kealan Vasquez, Hui Xiao, Yunus
  Zeytuncu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20062 (`arXiv:2507.20062v2`, submitted 2025-07-30);
  arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every mathematical definition, theorem, proposition, remark claim, and concrete series example in
Sections 1–3 of `arXiv:2507.20062v2` (Section 4 consists solely of open future-work prose) is
formalized inside `namespace Papers.arxiv_2507_20062` under standard Lean axioms:

1. **Sequential series convergence, $\lambda$-permutations, and Velleman's block-number theorem**:
   Sequential convergence of real series $\sum_{n=0}^{\infty} a_n$ via finite partial sums
   (`partialSum`, `SeriesTendsto`, `SeriesConverges`, `SeriesDiverges`, bridged to
   `Filter.IsSeriesConvergent` via `seriesConverges_iff_isSeriesConvergent`), conditionally
   divergent series (`IsConditionallyDivergent`), Krantz–McNeal $\lambda$-permutations
   (`IsLambdaPerm`), contiguous integer block counts (`finsetBlockCount`, `blockNumberSeq`,
   `HasBoundedBlockNumber`), and Velleman's equivalence
   (`isConvergencePreserving_iff_hasBoundedBlockNumber`,
   `isLambdaPerm_iff_hasBoundedBlockNumber_of_fixes`).
2. **Riemann rearrangement and Type R permutations**: Term decay to zero and unboundedness of both
   positive and nonpositive subsums for conditionally divergent series, connection to
   `Filter.IsConditionallyConvergent` and both the convergence and divergence clauses of Riemann's
   rearrangement theorem (`riemann_rearrangement_of_isConditionallyConvergent`), together with the
   explicit greedy Type R rearrangement permutation `riemannPerm a r` fixing any conditionally
   divergent (or conditionally convergent) real series to any prescribed target $r \in \mathbb{R}$
   (`isTypeRPerm_riemannPerm`, `seriesTendsto_riemannPerm`).
3. **Same-sign block decompositions and sandwich inequalities**: Decomposition of positive indices
   $P_S = \{n \in \mathbb{N} : a_n > 0\}$ and nonpositive indices
   $N_S = \{n \in \mathbb{N} : a_n \le 0\}$ into strictly alternating finite contiguous intervals
   (`posBlock`, `negBlock`, `iUnion_posBlock`, `iUnion_negBlock`), Inequalities (2.1) and (2.2)
   bounding permuted partial sums at negative-block endpoints (`permutedSumUpTo_negBlockEnd_bounds`,
   `permutedSumUpTo_negBlockEnd_orig_lower`, `permutedSumUpTo_negBlockEnd_orig_upper`), and the
   initial-zero reduction (`prependZero`, `typeRLambdaSumSet_prependZero`) removing any restriction
   on the sign of $a_0$.
4. **Main classification and trichotomy theorem (Section 3, Theorem 3.1)**: For every conditionally
   divergent series `a : ℕ → ℝ`, the set $Z_R$ (`typeRLambdaSumSet a`) of real sums achieved by
   Type R $\lambda$-permutations satisfies:
   - $Z_R = \emptyset$ if no Type R $\lambda$-permutation fixes `a`
     (`typeRLambdaSumSet_eq_empty_of_not_exists`);
   - $Z_R = \mathbb{R}$ (`Set.univ`) if $Z_R \neq \emptyset$ and both substantial properties $ST_P$
     (`HasPosSubstantialProp a`) and $ST_N$ (`HasNegSubstantialProp a`) hold
     (`typeRLambdaSumSet_eq_univ`);
   - $Z_R = \{r\}$ is a singleton if $Z_R \neq \emptyset$ and `a` violates $ST_P$ or violates
     $ST_N$ (`typeRLambdaSumSet_eq_singleton`);
   - In all cases, $Z_R$ is $\emptyset$, a singleton, or $\mathbb{R}$
     (`typeRLambdaSumSet_classification`, `typeRLambdaSumSet_trichotomy`,
     `setOf_isTypeRPerm_and_isLambdaPerm_trichotomy`).
5. **Explicit series realizing all three regimes**: Concrete conditionally divergent reciprocal-block
   series realizing $Z_R = \{0\}$ while violating both $ST_P$ and $ST_N$ (`squareBlockSeries`,
   formalizing Remark 3.2), $Z_R = \mathbb{R}$ while jointly satisfying $Z_R \neq \emptyset$,
   $ST_P$, and $ST_N$ (`harmonicBlockSeries`), and $Z_R = \emptyset$ (`imbalancedBlockSeries`),
   combined in `exists_conditionallyDivergent_all_three_regimes`.

## Section-to-Module Mapping

| Source Section (`TypeRLambda_draft.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Subsections 1.1–1.2, Section 2 (Definitions 2.1–2.7) | `Papers/arxiv_2507_20062/Defs.lean` | `SeriesTendsto`, `SeriesConverges`, `SeriesDiverges`, `seriesConverges_iff_isSeriesConvergent`, `IsConditionallyDivergent`, `IsLambdaPerm`, `finsetBlockCount`, `blockNumberSeq`, `blockNumberSeq_four_step_example`, `HasBoundedBlockNumber`, `posBlockRangeSum`, `negBlockRangeSum`, `IsTypeRPerm`, `IsTypeRLambdaPerm`, `typeRLambdaSumSet`, `HasPosSubstantialProp`, `HasNegSubstantialProp` |
| Subsection 1.1 (Velleman's block-number theorem) | `Papers/arxiv_2507_20062/Velleman.lean` | `SeriesTendsto.comp_perm_of_hasBoundedBlockNumber`, `isConvergencePreserving_iff_hasBoundedBlockNumber`, `isLambdaPerm_iff_hasBoundedBlockNumber_of_fixes`, `typeRLambdaSumSet_eq_setOf_isLambdaPerm` |
| Subsection 1.2 & Section 2 (Remark 2.4) | `Papers/arxiv_2507_20062/RiemannRearrangement.lean` | `IsRiemannRearrangeable`, `riemannPerm`, `isTypeRPerm_riemannPerm`, `seriesTendsto_riemannPerm`, `riemann_rearrangement_of_isConditionallyConvergent`, `IsConditionallyDivergent.exists_typeRPerm_fixesSeriesTo` |
| Section 2 (Definitions 2.1–2.2 & Remark 2.6, Inequalities (2.1)–(2.2)) | `Papers/arxiv_2507_20062/SignBlocks.lean` | `posBlock`, `negBlock`, `iUnion_posBlock`, `iUnion_negBlock`, `permutedSumUpTo_negBlockEnd_bounds`, `permutedSumUpTo_negBlockEnd_orig_lower`, `permutedSumUpTo_negBlockEnd_orig_upper`, `prependZero`, `typeRLambdaSumSet_prependZero` |
| Section 3 (Theorem 3.1) | `Papers/arxiv_2507_20062/MainTheorem.lean` | `typeRLambdaSumSet_eq_empty_of_not_exists`, `typeRLambdaSumSet_eq_univ`, `typeRLambdaSumSet_eq_singleton`, `typeRLambdaSumSet_classification`, `typeRLambdaSumSet_trichotomy`, `setOf_isTypeRPerm_and_isLambdaPerm_trichotomy` |
| Section 2 (Remark 2.8) & Section 3 (Remark 3.2) | `Papers/arxiv_2507_20062/Examples.lean` | `hasSubstantialProps_of_unit_block_bounds`, `squareBlockSeries`, `typeRLambdaSumSet_squareBlockSeries`, `harmonicBlockSeries`, `typeRLambdaSumSet_harmonicBlockSeries`, `imbalancedBlockSeries`, `typeRLambdaSumSet_imbalancedBlockSeries`, `exists_conditionallyDivergent_all_three_regimes` |
| Paper umbrella | `Papers/arxiv_2507_20062.lean` | Re-exports all modules above |
