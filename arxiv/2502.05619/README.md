# On the Subalgebra Lattice of Solvable Evolution Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Manuel Ladra, Pilar Páez-Guillán, and Andrés Pérez-Rodríguez,
*On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619v1`, submitted
2025-02-08). All definitions, examples, remarks, propositions, theorems, and corollaries of the
compiled source (`main.tex`) are formalized inside
`namespace Papers.arxiv_2502_05619` on top of canonical shared `PaperLib` and `Mathlib`
carriers, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Five compiled
statement discrepancies identified during formalization (characteristic and sign hypotheses or
statement typos) are accompanied by compiling disproofs and repaired theorems documented under
`## Formalization Notes` below.

## Source & Attribution

- **Title**: *On the subalgebra lattice of solvable evolution algebras*
- **Author(s)**: Manuel Ladra, Pilar Páez-Guillán, Andrés Pérez-Rodríguez
- **Copyright**: Copyright © 2025 Manuel Ladra, Pilar Páez-Guillán, Andrés Pérez-Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05619 (`arXiv:2502.05619v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Foundations (`PaperLib`)

Reusable algebra and lattice-theoretic prerequisites live in canonical `PaperLib` leaf modules:

- `PaperLib.Algebra.EvolutionAlgebra.Basic` & `.Structure`: finite-dimensional evolution
  algebras, natural bases, structure matrices, `OfMatrix`, annihilators, derived series, and
  nilpotency index characterizations (`[CLOR14, Thm. 2.7]`).
- `PaperLib.Algebra.EvolutionAlgebra.SubalgebraLattice`: two-sided ideal quotients
  (`NonAssocAlgebra.IdealQuotient`), subalgebra lattice correspondence
  (`subalgebraQuotientOrderIso`), upper-semimodular quotient inheritance (`[To_86, Lem. 1.2]`),
  quasi-ideals (`IsQuasiIdeal`), $J$-algebras (`IsJAlgebra`), supersolvability (`IsSupersolvable`),
  Anquela's modularity equivalence (Proposition 2.4, `[An_94, Thm. 2.2]`), Siciliano–Towers'
  lower-semimodularity equivalence (Proposition 2.5, `[ST_22, Thm. 5.1]`), Barnes' supersolvable
  lower-semimodularity theorem (`[Ba_67]`), solvability index (`IsSolvableOfIndex`), annihilator
  span (`[Ca_16, Prop. 1.5.3]`), quotient evolution algebras (`[Ca_16, Lem. 1.4.11]`), and basic
  ideal quotient invariance (Remark 2.1).
- `PaperLib.Algebra.Universal.DuallyBrouwerian`: `IsDistribLattice` and order-isomorphism /
  subalgebra-lattice distributivity transfer.

## Module & Theorem Map (`Papers/arxiv_2502_05619/`)

Entry umbrella: `Papers/arxiv_2502_05619.lean` (`Papers.arxiv_2502_05619`).

| Section / Compiled Item | Module (`Papers.arxiv_2502_05619.*`) | Key Declarations |
| :--- | :--- | :--- |
| §2.1 Eq. (2.1), `[CGOT_13, Rem. 2.6, Prop. 2.5]` | `Families` | `solvableOneDimDerivedMatrix`, `solvableOneDimDerived`, `isNilpotent_solvableOneDimDerived_iff`, `exists_algEquiv_solvableOneDimDerived_of_finrank_derivedSeries_one` |
| §2.1 Def. 2.2, Eq. (2.2) | `Families` | `solvableBlockDiagMatrix`, `solvableBlockLowerMatrix`, `InSolvableBlockFamily`, `InSolvableBlockFamily.exists_basicIdeal_quotient_nilpotent_and_isSolvable`, `InSolvableBlockFamily.isSolvable` |
| §2.1 Lem. 2.3, L217–219 | `BlockFamilyDrop` | `inSolvableBlockFamily_drop_nilpotent`, `arbitrarySolvabilityIndexMatrix`, `inSolvableBlockFamily_arbitrarySolvabilityIndex`, `isSolvableOfIndex_arbitrarySolvabilityIndex` |
| §3 Bound, Prop. 3.1, Prop. 3.2, Rem. 3.3 | `MaxIndexSolvable` | `solvabilityIndex_le_finrank_add_one`, `HasMaxSolvabilityIndex`, `hasMaxSolvabilityIndex_iff_finrank_squareSubmodule`, `exists_basis_and_oneDimSubalgebras_of_hasMaxSolvabilityIndex`, `exists_normalized_basis_of_hasMaxSolvabilityIndex` |
| §3 `[CGOT_13, Prop. 4.2, Thm. 4.5]`, Cor. 3.4, Lem. 3.5, Lem. 3.6 | `NilpotentMaxIndex` | `hasMaxNilpotencyIndex_iff_superdiag_ne_zero`, `hasMaxNilpotencyIndex_iff_hasMaxSolvabilityIndex_of_isNilpotent`, `subalgebra_eq_span_tail_of_hasMaxNilpotencyIndex`, `derivedSeries_penultimate_oneDimSubalgebras_le_two`, `twoDim_solvable_evolutionAlgebra_classification`, `twoDim_solvable_models_pairwise_nonisomorphic` |
| §4 Prop. 4.1 (L320), Rem. 4.2 (L326), Prop. 4.3 | `Supersolvable` | `isSupersolvable_of_isNilpotent`, `IsBlockLowerTriangularSolvable`, `isSupersolvable_of_blockLowerTriangularSolvable`, `InSolvableBlockFamily.isSupersolvable`, `isSupersolvable_diagMatrix`, `not_isSolvable_diagMatrix`, `finrank_covBy_top_of_isSupersolvable`, `isLowerModularLattice_subalgebra_of_isSupersolvable` |
| §4 Thm. 4.4, Rem. 4.5 (L350) | `SupersolvableClassification` | `exists_finrank_one_ideal_iff`, `isSupersolvable_solvable_evolutionAlgebra_iff`, `remark45Matrix`, `not_isBasicIdeal_remark45Ideal`, `not_exists_finrank_one_ideal_remark45Matrix`, `not_isSupersolvable_remark45Matrix` |
| §5 Thm. 5.1, Ex. 5.2 | `NilpotentDistributive` | `isDistributiveLattice_subalgebra_tfae`, `example52Matrix`, `hasMaxSolvabilityIndex_example52Matrix`, `finrank_one_subalgebra_example52Matrix_iff`, `finrank_two_subalgebra_example52Matrix_iff` (`ringChar K ≠ 2, 3`), `not_isDistributiveLattice_example52Matrix`, `exists_extra_twoDimSubalgebra_example52Matrix_of_ringChar_eq_three` |
| §5 Ex. 5.3, Prop. 5.4, Ex. 5.5 (L502), Ex. 5.6, Cor. 5.7, Ex. 5.8 (L631) | `NilpotentLattice` | `example53Matrix`, `isDistributiveLattice_example53Matrix`, `not_subalgebra_total_example53Matrix`, `mul_self_eq_zero_mem_annihilator_of_isModularLattice`, `example55Matrix`, `evolutionAlgebra_cube_ne_neg_basis`, `not_isModularLattice_example55Matrix`, `not_isModularLattice_example56Matrix_complex`, `isModularLattice_example56Matrix_real`, `isModularLattice_iff_isDistributiveLattice_of_finrank_annihilator_eq_one`, `isModularLattice_example58Matrix_complex`, `not_isDistributiveLattice_example58Matrix_complex` |
| §6 Lem. 6.1, Cor. 6.2 | `SolvableOneDimModularity` | `solvable_finrank_derivedSeries_one_modularity_tfae`, `not_isModularLattice_pi_solvable_finrank_derivedSeries_one` |
| §6 Thm. 6.3 | `SolvableBlockNormalForm`, `SolvableBlockQuotient`, `SolvableModularity` | `isDistributiveLattice_of_normalized_block_basis`, `blockOneSquareSubmodule`, `isNilpotent_idealQuotient_blockOneSquare`, `inSolvableBlockFamily_modularity_tfae`, `inSolvableBlockFamily_normalForm_of_hasMaxSolvabilityIndex`, `inSolvableBlockFamily_normalForm_of_isModularLattice` |
| §6 Lem. 6.4, Lem. 6.5, Prop. 6.6 | `SolvableDerivedCriteria`, `SolvableDerivedNecessary` | `isSolvableOfIndex_idealQuotient_derivedSeries`, `annihilator_literal_span_ne_of_pos_m`, `lemma65_literal_counterexample`, `annihilator_element_eq_span_of_hasMaxSolvabilityIndex`, `isBasicIdeal_derivedSeries_penultimate_or_last_of_isModularLattice` |
| §6 Rem. 6.7 (L816), Cor. 6.8, Rem. 6.9 (L826) | `SolvableDerivedCorollaries` | `remark67Matrix`, `remark67_not_isModularLattice`, `not_two_consecutive_not_isBasicIdeal_derivedSeries_of_isModularLattice`, `remark69Literal_not_isSolvable`, `remark69Literal_derivedSeries_one_ne`, `remark69Matrix`, `remark69_hasMaxSolvabilityIndex`, `remark69_not_two_consecutive_not_isBasicIdeal`, `remark69_not_isModularLattice` |
| §6 Thm. 6.10 | `SolvableMatrixNormalForm`, `SolvableSupersolvableMatrix` | `isBlockLowerTriangularWithBlocks_iff`, `isSupersolvableMaxIndexMatrix_iff`, `exists_perm_unitsSMul_isSupersolvableMaxIndexMatrix_of_isSupersolvable`, `isSupersolvable_maxIndex_solvable_tfae` |
| §6 Cor. 6.11 (L867) | `SolvableBlockSubalgebras`, `SolvableNormalFormSubalgebraDecomp`, `SolvablePrefixPropagation`, `SolvableModularitySufficiency`, `SolvableModularityCharacterization` | `subalgebra_structure_of_blockNormalForm`, `isModularLattice_of_not_forbiddenSubalgCondition`, `not_forbiddenSubalgCondition_of_isModularLattice`, `not_forbiddenSubalgConditionLiteral_of_blockNormalForm`, `corollary611_literal_false`, `corollary611_literal_not_universal`, `isModularLattice_iff_not_forbiddenSubalgCondition_of_normalForm`, `isModularLattice_maxIndex_solvable_iff`, `isModularLattice_maxIndex_solvable_iff_exists` |
| §6 Rem. 6.12 (L880) | `SolvableRemark612` | `remark612Matrix`, `remark612_hasMaxSolvabilityIndex`, `remark612_isSupersolvableMaxIndexMatrix`, `remark612_not_forbiddenSubalgCondition`, `remark612_isModularLattice`, `remark612_all_isQuasiIdeal`, `remark612_exists_pair_subalg`, `remark612_subalgebra_classification`, `remark612_hasse_covers` |

## Formalization Notes

All line references below refer to `main.tex` (`arXiv:2502.05619v1`,
2025-02-08). Each statement discrepancy is verified by a compiling counterexample or disproof
theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alongside the
repaired theorem and downstream results.

1. **Characteristic restriction in Example 5.2 (`main.tex:398–439`)**:
   Example 5.2 defines the 3-dimensional evolution algebra over a field $\mathbb{K}$ with
   $e_1^2 = 2e_1 + 2e_2 + 4e_3$, $e_2^2 = 2e_1 + 2e_2$, $e_3^2 = -4e_1 - 4e_2 - 4e_3$ and
   tabulates its subalgebras, listing $\mathrm{span}\{e_1 + e_2, e_3\}$ as the unique 2-dimensional
   subalgebra. While Section 2.1 sets $\mathrm{char}\,\mathbb{K} \neq 2$ for several families (and
   over $\mathrm{char}\,\mathbb{K} = 2$ the structure constants vanish identically), uniqueness of
   $\mathrm{span}\{e_1 + e_2, e_3\}$ also fails in characteristic $3$: when
   $\mathrm{char}\,\mathbb{K} = 3$, one has $e_1^2 = 2e_1 + 2(e_2 - e_3)$ and
   $(e_2 - e_3)^2 = e_1 + (e_2 - e_3)$, so $\mathrm{span}\{e_1, e_2 - e_3\}$ is a second
   2-dimensional subalgebra.
   - **Counterexample**:
     `Papers.arxiv_2502_05619.exists_extra_twoDimSubalgebra_example52Matrix_of_ringChar_eq_three`
     (`Papers/arxiv_2502_05619/NilpotentDistributive.lean`) constructs
     $\mathrm{span}\{e_1, e_2 - e_3\}$ as a 2-dimensional subalgebra distinct from
     $\mathrm{span}\{e_1 + e_2, e_3\}$ whenever `ringChar K = 3` (which also satisfies
     `ringChar K ≠ 2`).
   - **Repair**: `Papers.arxiv_2502_05619.finrank_two_subalgebra_example52Matrix_iff` adds the
     characteristic hypothesis `(hchar3 : ringChar K ≠ 3)` alongside `(hchar2 : ringChar K ≠ 2)`.

2. **Exponent typo in Example 5.5 (`main.tex:504`)**:
   Line 504 reads "$e_1^2 = e_4 + e_5 + e_6$, $e_2^2 = -e_5$, $e_3^3 = -e_6$ and
   $e_4^2 = e_5^2 = e_6^2 = 0$", writing $e_3^3 = -e_6$ instead of $e_3^2 = -e_6$. In any
   evolution algebra with natural basis $\{e_i\}$, one has $e_3^3 = e_3^2 e_3 = a_{33} e_3^2$;
   thus an equality $e_3^3 = -e_6$ would force $a_{33} a_{36} = -1$ (so $a_{33} \neq 0$) while
   simultaneously having $e_3$-coefficient $a_{33}^2 = 0$, a contradiction.
   - **Disproof**: `Papers.arxiv_2502_05619.evolutionAlgebra_cube_ne_neg_basis`
     (`Papers/arxiv_2502_05619/NilpotentLattice.lean`) proves that `(b i * b i) * b i ≠ -(b j)`
     for every `i ≠ j` in any evolution algebra with natural basis `b` over a field `K`.
   - **Repair**: `Papers.arxiv_2502_05619.example55Matrix` defines the intended structure matrix
     with $e_3^2 = -e_6$, for which `isNilpotent_example55Matrix`,
     `mul_self_eq_zero_mem_annihilator_example55Matrix`, `not_isUpperModularLattice_example55Matrix`,
     and `not_isModularLattice_example55Matrix` verify all claims of Example 5.5.

3. **Sign typo in Remark 6.9 (`main.tex:827`)**:
   Line 827 writes $e_4^2 = -e_2 + e_3 + e_4$ instead of $e_4^2 = -e_2 - e_3 - e_4$. Under the
   literal sign $+e_3 + e_4$ over any field $\mathbb{K}$ with $\mathrm{char}\,\mathbb{K} \neq 2$, the
   element $u = 2^{-1}(e_1 + e_3 + e_4)$ satisfies $u^2 = u$ and $u \neq 0$, so the algebra is
   not solvable (hence does not have maximum index of solvability) and
   $\mathcal{E}^2 \neq \mathrm{span}\{e_1, e_2, e_3 + e_4\}$.
   - **Counterexamples**: `Papers.arxiv_2502_05619.remark69Literal_not_isSolvable` proves
     `¬ IsSolvable K (OfMatrix (remark69LiteralMatrix K))` whenever `ringChar K ≠ 2`, and
     `Papers.arxiv_2502_05619.remark69Literal_derivedSeries_one_ne` proves that $\mathcal{E}^2$
     for `remark69LiteralMatrix K` does not equal $\mathrm{span}\{e_1, e_2, e_3 + e_4\}$.
   - **Repair**: `Papers.arxiv_2502_05619.remark69Matrix` uses $e_4^2 = -e_2 - e_3 - e_4$;
     `remark69_derivedSeries_{one,two,three,four}`, `remark69_hasMaxSolvabilityIndex`,
     `remark69_not_two_consecutive_not_isBasicIdeal`, `remark69_not_isQuasiIdeal_subalg1`, and
     `remark69_not_isModularLattice` (`Papers/arxiv_2502_05619/SolvableDerivedCorollaries.lean`)
     confirm all claimed properties of the counterexample to Corollary 6.8.

4. **Projection test in Corollary 6.11 and Remark 6.12 (`main.tex:868, 873, 881`)**:
   Corollary 6.11 (`main.tex:868`, proof at `main.tex:873`, and repeated in Remark 6.12 at
   `main.tex:881`) states the forbidden subalgebra condition on
   $U = K + \mathrm{span}\{e_i - e_{i+1}, e_j \pm e_{j+1}\}$ with $i < j$ as requiring
   $\pi_{i(i+1)}(e_j) \notin \langle e_i - e_{i+1}\rangle$ or
   $\pi_{i(i+1)}(e_{j+1}) \notin \langle e_i - e_{i+1}\rangle$. Because $(i, i+1)$ and
   $(j, j+1)$ are distinct $2 \times 2$ diagonal blocks with $i < j$ (hence $i + 1 < j$), we always
   have $\pi_{i(i+1)}(e_j) = \pi_{i(i+1)}(e_{j+1}) = 0 \in \langle e_i - e_{i+1}\rangle$.
   Consequently, the literal condition never triggers, rendering the stated equivalence false
   (Remark 6.12's example tests $\pi_{12}(e_3^2)$ and $\pi_{12}(e_4^2)$, confirming that the
   intended condition tests the projections of $e_j^2$ and $e_{j+1}^2$). Additionally, in the
   necessity proof (`main.tex:873`), restricting $K$ to
   $K' = K \cap \mathrm{span}\{e_s \mid s < j\}$ ensures both
   $K' + \mathrm{span}\{e_i - e_{i+1}, e_j \pm e_{j+1}\}$ remain closed under multiplication.
   - **Disproofs**: `Papers.arxiv_2502_05619.not_forbiddenSubalgConditionLiteral_of_blockNormalForm`,
     `Papers.arxiv_2502_05619.corollary611_literal_false`, and
     `Papers.arxiv_2502_05619.corollary611_literal_not_universal`
     (`Papers/arxiv_2502_05619/SolvableModularityCharacterization.lean`) show that over every field
     $K$ with `ringChar K ≠ 2`, `OfMatrix (remark69Matrix K)` satisfies all hypotheses of
     Corollary 6.11 and the literal projection condition vacuously, yet its subalgebra lattice is
     not modular.
   - **Repair**: Using `ForbiddenSubalgCondition b` (testing $\pi_{i(i+1)}(e_j^2)$ and
     $\pi_{i(i+1)}(e_{j+1}^2)$), `isModularLattice_iff_not_forbiddenSubalgCondition_of_normalForm`,
     `isModularLattice_maxIndex_solvable_iff`, and `isModularLattice_maxIndex_solvable_iff_exists`
     (`Papers/arxiv_2502_05619/SolvableModularityCharacterization.lean`) formalize the full repaired
     characterization, and `remark612_not_forbiddenSubalgCondition` (`SolvableRemark612.lean`)
     verifies Remark 6.12 under this squared condition.

5. **Spanning basis tail and nonzero hypothesis in Lemma 6.5 (`main.tex:779–781`)**:
   Lemma 6.5 (`main.tex:779–781`) states that for an $n$-dimensional solvable evolution algebra
   $\mathcal{E}$ with maximum index of solvability satisfying
   $e_n^2 = -e_1^2 - \dots - e_m^2$ and an absolute nilpotent element $u \in \mathcal{E}$, one has
   $\mathrm{ann}_{\mathcal{E}}(u) = \mathrm{span}\{u, e_{m+1}, \dots, e_n\}$. This literal equality
   fails whenever $1 \le m \le n - 1$: at $u = 0$, $\mathrm{ann}_{\mathcal{E}}(0) = \mathcal{E}$
   contains $e_1 \notin \mathrm{span}\{0, e_{m+1}, \dots, e_n\}$; for $u \neq 0$ with $u^2 = 0$,
   the $e_n$-component of $u$ is nonzero and $e_n^2 \neq 0$, so $e_n u \neq 0$ and thus
   $e_n \notin \mathrm{ann}_{\mathcal{E}}(u)$ (matching `main.tex:785, 812`, where the tail runs over
   $e_{m+1}, \dots, e_{n-1}$).
   - **Disproofs**: `Papers.arxiv_2502_05619.annihilator_literal_span_ne_of_pos_m` and
     `Papers.arxiv_2502_05619.lemma65_literal_counterexample`
     (`Papers/arxiv_2502_05619/SolvableDerivedCriteria.lean`).
   - **Repair**: `Papers.arxiv_2502_05619.annihilator_element_eq_span_of_hasMaxSolvabilityIndex`
     (`Papers/arxiv_2502_05619/SolvableDerivedCriteria.lean`) includes `(hu0 : u ≠ 0)` and restricts
     the tail basis vectors to `Fin (n - 1 - m)` (spanning $\{u, e_{m+1}, \dots, e_{n-1}\}$). The
     theorem signature also retains `(hchar : ringChar K ≠ 2)` to match the paper's proof via
     Proposition 3.2, although the Lean proof itself holds without using that hypothesis.
