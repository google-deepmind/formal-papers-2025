# Classification of Small Binary Bibraces via Bilinear Maps (`arXiv:2510.05848v1` v1)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberto Civino and Valerio Fedele, *"Classification of small binary
bibraces via bilinear maps"* (`arXiv:2510.05848v1`). All formalized definitions, propositions,
lemmas, theorems, and enumerative identities are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Scope:** All theoretical definitions, theorems, propositions, lemmas, corollaries, all
enumerative rows of Table `tab:num` ($n \le 8$), all isomorphism-class counts of Table `tab:class`
($n \le 8$, $m \le 6$), the $\Lambda_4$ rank-sequence counterexample (Example `example`, Table
`tab:ranks`), enumerative identities ($N(4)$, $N(8)$, $|\mathrm{GL}(5,\mathbb{F}_2)|$,
$|\mathrm{GL}(6,\mathbb{F}_2)|$, and the $\Lambda_6$ plane count), and all $8$ nondegenerate
$\Lambda_6$ congruence orbits $C_1, \dots, C_8$ of Table `tab:nondeg` are formalized. The
degenerate Table `tab:deg` partition sum ($C_9, \dots, C_{14}$) is formally refuted in
`degTwoDimOrbitSizes_sum_lt_deg_subspace_count` (see `## Formalization Notes`, item 3).

## Formalization Notes

The notes below record statement, guard, and arithmetic observations on Roberto Civino and
Valerio Fedele, *"Classification of small binary bibraces via bilinear maps"* (`arXiv:2510.05848v1`,
`SmallBibracesClassification.tex`).

1. **Primitivity quotient condition (`SmallBibracesClassification.tex`, Section 3.1, line 281)**:
   - **Source statement**: Defines a binary alternating algebra $R$ to be primitive when
     $\mathrm{Ann}(R/R^2) = 0$ (*"or, equivalently, $W = R^2$"*, where $W = \mathrm{Ann}(R)$).
   - **Note**: Because $R^2 \le \mathrm{Ann}(R)$, multiplication in the quotient algebra
     $R/R^2$ is identically zero, so $\mathrm{Ann}(R/R^2) = R/R^2$ for every binary alternating
     algebra $R$ (`annihilator_quotient_squareSubspace_eq_top`). Thus $\mathrm{Ann}(R/R^2) = 0$
     forces $R = R^2 = 0$, excluding all non-trivial binary alternating algebras (for instance, on
     `nontrivialFin3AlternatingAlgebra.AlgSpace` in `BibraceAlgebra.lean`, $\dim(R) = 3$,
     $\dim(\mathrm{Ann}(R)) = \dim(R^2) = 1$, and
     $\dim(\mathrm{Ann}(R/R^2)) = \dim(R/R^2) = 2 \ne 0$, proved in
     `nontrivialFin3_isPrimitive_and_quotient_annihilator_eq_top`). The condition intended alongside
     it (*"or, equivalently, $W = R^2$"*, line 281) is $\mathrm{Ann}(R)/R^2 = 0$, i.e.,
     $\mathrm{Ann}(R) = R^2$.
   - **Formalization**: `IsPrimitiveBinaryAlternatingAlgebra` in
     `Papers/arxiv_2510_05848/PrimitiveAlgebras.lean` defines primitivity directly as
     `BinaryAlternatingAlgebra.annihilator R = BinaryAlternatingAlgebra.squareSubspace R`, with
     quotient reduction witnessed by `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl` and
     `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl_witness`.

2. **Lower bound on $\dim(R^2)$ for primitive algebras (`SmallBibracesClassification.tex`,
   Section 3.1, Proposition, item 1, line 292)**:
   - **Source statement**: States $1 + (m \bmod 2) \le \dim(R^2) \le \dim(\Lambda_m)$ for a
     primitive binary alternating algebra $R = V \oplus R^2$ with $V \simeq \mathbb{F}_2^m$.
   - **Note**: When $m = 0$ (i.e., $R = \mathrm{Ann}(R) = 0$, the zero algebra), $R$ is
     trivially primitive with $\dim(R^2) = 0 < 1 + (0 \bmod 2) = 1$
     (`primitive_dim_zero_lt_one`). For $m = 1$, `sCount_one_left` (`MatrixSpaceCount.lean`) shows
     no nondegenerate alternating subspaces exist ($s(1, d) = 0$ for $d \ge 1$). For all $m \ge 2$,
     the lower and upper bounds $1 + (m \bmod 2) \le \dim(R^2) \le \dim(\Lambda_m)$ hold, and
     `no_primitive_of_finrank_altMatrix_lt` rules out primitive algebras whenever $\dim(R^2) >
     \dim(\Lambda_m)$.
   - **Formalization**: `primitive_finrank_squareSubspace_bounds` in
     `Papers/arxiv_2510_05848/PrimitiveAlgebras.lean` assumes `(hm : 2 ≤ m)`.

3. **Total $2$-dimensional subspaces of $\Lambda_6$ and degenerate orbit sum
   (`SmallBibracesClassification.tex`, Section 3.3, lines 423–429 and Tables `\label{tab:nondeg}`–
   `\label{tab:deg}`, lines 432–482)**:
   - **Source statement**: Line 424 expresses the total number of $2$-dimensional subspaces of
     $\Lambda_6$ by the exact formula $\frac{(2^{15} - 1)(2^{15} - 2)}{6}$ (equal to
     $178{,}940{,}587$). Table `tab:nondeg` lists $8$ nondegenerate orbits summing to
     $168{,}732{,}256$, and Table `tab:deg` lists $6$ degenerate orbits $C_9, \dots, C_{14}$ whose
     cardinalities sum to $6{,}867{,}381$.
   - **Note**: Over $\mathbb{F}_2$, $\dim(\Lambda_6) = \binom{6}{2} = 15$, so the Gaussian
     binomial coefficient counting $2$-dimensional subspaces of $\Lambda_6$ is
     $$\binom{15}{2}_2 = \frac{(2^{15} - 1)(2^{15} - 2)}{(2^2 - 1)(2^2 - 2)}
       = \frac{32{,}767 \times 32{,}766}{6} = 178{,}940{,}587.$$
     Subtracting the $168{,}732{,}256$ nondegenerate $2$-dimensional subspaces
     (`nondegAltSubspaceCount_six_two`) leaves $178{,}940{,}587 - 168{,}732{,}256 = 10{,}208{,}331$
     degenerate $2$-dimensional subspaces. However, the $6$ degenerate orbit sizes listed in Table
     `tab:deg` sum only to $6{,}562{,}080 + 36{,}456 + 73{,}728 + 3{,}072 + 182{,}280 + 9{,}765 =
     6{,}867{,}381 < 10{,}208{,}331$ (a shortfall of $3{,}340{,}950$).
   - **Formalization**: `totalTwoDimSubspaces_altMatrixF2_six` in
     `Papers/arxiv_2510_05848/SelfCongruenceClassification.lean` proves the exact count
     $178{,}940{,}587$, `nondegTwoDimOrbitSizes_sum_eq` verifies the exact sum $168{,}732{,}256$ of
     the $8$ nondegenerate orbit sizes in Table `tab:nondeg`, and
     `degTwoDimOrbitSizes_sum_lt_deg_subspace_count` formally verifies the degenerate subspace
     count $10{,}208{,}331$, the sum $6{,}867{,}381 < 10{,}208{,}331$, and the inequality
     $168{,}732{,}256 + 6{,}867{,}381 \ne \text{total}$.

4. **Typo in Proposition `\label{conjcongr}` (`SmallBibracesClassification.tex`, Section 3.3,
   line 495)**:
   - **Source statement**: Prints `$\syp(C_2)\cap\syp(C_2)$` where $\mathrm{Sp}(C_1) \cap
     \mathrm{Sp}(C_2)$ is meant (as written in the following Remark at line 510).
   - **Formalization**: `areConjugate_symplecticStabilizer_inf_of_congr` in
     `Papers/arxiv_2510_05848/SelfCongruenceClassification.lean` states conjugacy between
     `symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂` and
     `symplecticStabilizer C₁ ⊓ symplecticStabilizer C₂`.

## Source & Attribution

- **Title**: Classification of small binary bibraces via bilinear maps
- **Authors**: Roberto Civino, Valerio Fedele
- **Copyright**: Copyright © 2025 Roberto Civino and Valerio Fedele (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2510.05848 (`arXiv:2510.05848v1`, submitted 2025-10-07, `math.RA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0
  at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules in
  `Papers/arxiv_2510_05848/`, the root module `Papers/arxiv_2510_05848.lean`, `README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation of `arXiv:2510.05848v1`. Mathematical definitions,
  statements, and proofs have been translated and formalized in Lean 4; no endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Module Structure & Paper Correspondence

All declarations live in `namespace Papers.arxiv_2510_05848` and are re-exported by
`Papers/arxiv_2510_05848.lean`.

1. **`Papers.arxiv_2510_05848.BibraceAlgebra`** (Section 2):
   - `BinaryBibraceOp`, `BinaryBibraceOp.ident_eq_zero`, `BinaryBibraceOp.CircSpace`,
     `BinaryBibraceOp.trivial`, `BinaryBibraceEquiv`: binary bibraces $(R, +, \circ)$ over
     $\mathbb{F}_2$-vector spaces, satisfying the biskew brace identities $(x + y) \circ z =
     x \circ z + z + y \circ z$ and $x \circ y + z = ((x + z) \circ z) \circ (y + z)$, and
     binary bibrace isomorphisms.
   - `BinaryBibrace.biskew_identities_iff_dual_normalisation`: equivalence between the biskew brace
     identities and the dual normalisation condition that the right $\circ$-translation subgroup
     $T_\circ(R)$ normalises $T_+(R)$ and vice versa inside $\mathrm{Perm}(R)$.
   - `IsBinaryAlternatingAlgebra`, `BinaryAlternatingAlgebra.annihilator`,
     `BinaryAlternatingAlgebra.squareSubspace`, `BinaryAlternatingAlgebra.squareSubspace_le_annihilator`:
     binary alternating algebras ($x^2 = 0$, $(x \cdot y) \cdot z = 0$) and the inclusion
     $R^2 \le \mathrm{Ann}(R)$.
   - `BinaryAlternatingAlgebraOp`, `BinaryBibraceOp.equivAlternatingAlgebraOp`,
     `BinaryBibraceEquiv.equivAlgSpaceRingEquiv`,
     `BinaryBibraceOp.nonempty_equiv_iff_algSpace_ringEquiv`: isomorphism of categories between
     binary bibraces and binary alternating algebras via $x \cdot y = x + y + x \circ y$ and
     $x \circ y = x + y + x \cdot y$.

2. **`Papers.arxiv_2510_05848.MatrixSpaceCount`** (Section 1, Section 2.1, Section 3
   `\label{sect:count}`, Table `\label{tab:num}`, Section 3.3 Table `\label{tab:nondeg}`):
   - `nontrivialStructureCount`, `nontrivialStructureCount_four` ($105$),
     `nontrivialStructureCount_eight` ($117{,}833{,}335{,}446{,}015$),
     `nontrivialStructureCount_eight_bounds` ($2^{46} < N(8) < 2^{47}$): exact counts of non-trivial
     binary bibrace structures on $\mathbb{F}_2^n$.
   - `AltMatrixF2`, `stdAltBasisF2`, `finrank_altMatrixF2`, `natCard_altMatrixF2`: space
     $\Lambda_m$ of $m \times m$ binary skew-symmetric matrices over $\mathbb{F}_2$.
   - `altHorizConcat`, `altSeqRadical`, `rank_altHorizConcat_add_finrank_radical`,
     `rank_altHorizConcat_eq_iff_radical_eq_bot`: horizontal concatenation
     $[B_1 \mid \dots \mid B_d]$ and rank-radical duality.
   - `sCount`, `tCount`, `tCount_eq_qBinom`, `tCount_eq_div_prod`, `sum_qBinom_mul_sCount`,
     `sCount_one_right_of_odd`, `sCountRec`, `sCount_eq_sCountRec`, and all row evaluations of
     Table `tab:num` ($m \le 6$).
   - `altSubspaceRadical`, `IsNondegenerateAltSubspace`, `nondegAltSubspaceCount`,
     `sCount_eq_sum_nondegAltSubspaceCount`, `nondegAltSubspaceCount_six_one` ($13{,}888$),
     `nondegAltSubspaceCount_six_two` ($168{,}732{,}256$), and
     `six_mul_nondegAltSubspaceCount_six_two_add_three_mul_six_one` ($1{,}012{,}435{,}200$).

3. **`Papers.arxiv_2510_05848.BilinearRepresentation`** (Section 2.1 `\label{product}`, Section 3.2 Theorem `\label{congruent}`):
   - `IsNondegenerateAltMap`, `alternatingAlgebraOpOfAltMap`,
     `annihilator_alternatingAlgebraOpOfAltMap_eq_prod`, `inducedAltMap`,
     `inducedAltMapComplement`, `isNondegenerateAltMap_inducedAltMapComplement`,
     `ringEquivAlternatingAlgebraOfComplement`: bijection up to isomorphism between binary
     alternating algebras and nondegenerate alternating bilinear maps $V \times V \to W$.
   - `altMapOfMatrices`, `alternatingAlgebraOpOfMatrices`, `extendedAltMatrix`,
     `dotProduct_extendedAltMatrix_mulVec`, `isNondegenerateAltMap_altMapOfMatrices_iff`,
     `annihilator_alternatingAlgebraOpOfMatrices_eq_prod`,
     `finrank_squareSubspace_alternatingAlgebraOpOfMatrices`: matrix representation on
     $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ and the identity $\dim(R^2) = \dim\langle B_1, \dots,
     B_d \rangle$.
   - `altMatrixCongrEquiv`, `AreCongruentAltSubspaces`, `nonempty_ringEquiv_iff_areCongruentAltSubspaces`:
     equivalence between ring isomorphism of nondegenerate matrix-defined binary alternating
     algebras and $\mathrm{GL}(m, \mathbb{F}_2)$-congruence of their matrix spans.

4. **`Papers.arxiv_2510_05848.PrimitiveAlgebras`** (Section 3.1, Proposition items 1–3,
   Table `\label{tab:class}`):
   - `IsPrimitiveBinaryAlternatingAlgebra`, `idealOfAnnihilatorSubmodule`,
     `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl`,
     `isPrimitiveBinaryAlternatingAlgebra_quotient_of_compl_witness`,
     `annihilator_quotient_squareSubspace_eq_top`,
     `nontrivialFin3_isPrimitive_and_quotient_annihilator_eq_top`: primitivity
     ($\mathrm{Ann}(R) = R^2$), quotient reduction by central ideals, null-square quotient
     annihilation, and explicit non-degenerate witnesses.
   - `zeroExtendAltSeq`, `altSeqRadical_zeroExtendAltSeq`,
     `altHorizConcat_zeroExtendAltSeq_rank`, `span_range_zeroExtendAltSeq`: zero-padding
     extensions preserving rank and matrix span.
   - `primitive_finrank_squareSubspace_bounds`, `primitive_dim_zero_lt_one`,
     `no_primitive_of_finrank_altMatrix_lt`, `nonempty_ringEquiv_of_finrank_one`,
     `nonempty_ringEquiv_of_finrank_two_ambient`, `stdThreeTwo`, `stdThreeThree`,
     `stdThreeTwo_nondegenerate_and_isPrimitive`, `stdThreeThree_nondegenerate_and_isPrimitive`,
     `areCongruentAltSubspaces_dim_three_of_finrank_two`, `primitive_dim_three_classification`,
     `nondegenerate_dim_three_pad_classification`, `natCard_generalLinearGroup_six`: dimension
     bounds $1 + (m \bmod 2) \le \dim(R^2) \le \binom{m}{2}$ for $m \ge 2$, $m=0$ counterexample
     and over-large dimension exclusion, uniqueness for $\dim(R^2) = 1$ (including $m = 2$),
     complete classification for $m \le 3$ (Table `tab:class`) including zero-padded non-primitive
     algebras, and $|\mathrm{GL}(6, \mathbb{F}_2)| = 20{,}158{,}709{,}760$.

5. **`Papers.arxiv_2510_05848.PrimitiveAndRanks`** (Section 3.2 `\label{sec:ranks}`, Theorem
   `\label{ranks}`, Example `\label{example}`, Table `\label{tab:ranks}`):
   - `ascendantRankSeq`, `ascendantRankSeq_pairwise_le`, `ascendantRankSeq_length`,
     `rank_altMatrixCongrEquiv`, `ascendantRankSeq_map_altMatrixCongrEquiv`,
     `isEmpty_ringEquiv_of_ascendantRankSeq_ne`: congruence invariance of the ascendant rank
     sequence of $\langle B_1, \dots, B_d \rangle$.
   - `exampleSeqB`, `exampleSeqC`, `exampleSubspaceB`, `exampleSubspaceC`, `example_nondegenerate`,
     `ascendantRankSeq_example_eq`, `not_areCongruentAltSubspaces_example`,
     `isEmpty_ringEquiv_example`: explicit $3$-dimensional nondegenerate subspaces
     $\mathcal{B}, \mathcal{C} \le \Lambda_4$ sharing ascendant rank sequence
     $(2, 2, 2, 4, 4, 4, 4)$ yet inducing non-isomorphic algebras.

6. **`Papers.arxiv_2510_05848.SelfCongruenceClassification`** (Section 3.3
   `\label{selfcongruence}`,
   Tables `\label{tab:nondeg}`–`\label{tab:deg}`):
   - `selfCongruenceGroup`, `symplecticStabilizer`, `symplecticStabilizer_inf_le_add`,
     `symplecticStabilizer_inf_add_eq`: self-congruence subgroup $\mathrm{SC}(\mathcal{B}) \le
     \mathrm{GL}(m, \mathbb{F}_2)$ and symplectic stabilizers $\mathrm{Sp}(B)$.
   - `conj_symplecticStabilizer_inf_eq_of_congr`, `areConjugate_symplecticStabilizer_inf_of_congr`:
     conjugacy of $\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)$ and $\mathrm{Sp}(C_1) \cap
     \mathrm{Sp}(C_2)$ under congruence.
   - `symplecticStabilizer_inf_le_selfCongruenceGroup`, `selfCongruenceGroup_le_normalizer`,
     `mem_selfCongruenceGroup_iff_mem_normalizer`,
     `selfCongruenceGroup_eq_closure_union_transversal`,
     `selfCongruenceGroup_index_eq_natCard_orbit`: normalizer reduction, right transversal
     generation, and orbit-stabilizer index formula.
   - `totalTwoDimSubspaces_altMatrixF2_six`, `nondegTwoDimOrbitSizes_sum_eq`,
     `degTwoDimOrbitSizes_sum_lt_deg_subspace_count`: exact $2$-dimensional subspace count in
     $\Lambda_6$, verification of the nondegenerate orbit sum in Table `tab:nondeg`, and refutation
     of the Table `tab:deg` degenerate orbit sum ($6{,}867{,}381 < 10{,}208{,}331$).

7. **`Papers.arxiv_2510_05848.BitmaskLinearAlgebra`** (Computational invariants for $m \le 6$):
   - `ofBits`, `vecBits`, `dotBits`, `matRowsBits`, `toSeqRows`, `kerCountBits`,
     `linCombRowsBits`, `seqRankListBits`, `subplaneRankMultiset`, `isNondegenerateBits`:
     verified `Nat`-bitmask linear-algebra engine over $\mathbb{F}_2$.
   - `ascendantRankSeq_eq_seqRankListBits`, `subplaneRankMultiset_eq_of_congr`,
     `isNondegenerate_of_radCountBits`: soundness bridges from bitmask computations to matrix
     ranks, subplane rank multisets, and nondegeneracy.

8. **`Papers.arxiv_2510_05848.OrbitCounting`** (Orbit counting and Table `\label{tab:class}`
   bridges):
   - `countCongrBits`, `countSCBound`, `notCongrCheck`,
     `natCard_selfCongruenceGroup_le_countSCBound`,
     `not_areCongruentAltSubspaces_of_notCongrCheck`: verified affine-subspace congruence solver
     for stabilizer upper bounds and pairwise non-congruence certificates.
   - `nondegSubspaceSetoid`, `nondegOrbitCount`, `complete_orbit_partition_of_sum_eq`,
     `algIsoSetoid`, `primitiveAlgIsoSetoid`, `natCard_primitiveAlgIso_eq_nondegOrbitCount`,
     `natCard_algIso_eq_sum_nondegOrbitCount`: master orbit-partition theorem and bridges to
     isomorphism classes of binary alternating algebras.

9. **`Papers.arxiv_2510_05848.SmallOrbitClassification`** (Table `\label{tab:class}` for
   $m \in \{2, 3\}$, $m = 4$, $(m = 5, d \le 2)$, $(m = 6, d = 1)$):
   - `nondegOrbitCount_two_one`, `natCard_algIso_two`, `nondegOrbitCount_three_two`,
     `nondegOrbitCount_three_three`, `natCard_algIso_three_two`,
     `natCard_algIso_three_of_three_le` (and `natCard_primitiveAlgIso_*`): exact counts for $m \le
     3$.
   - `nondegOrbitCount_four_one`..`nondegOrbitCount_four_four`,
     `natCard_primitiveAlgIso_four_one`..`four`, `natCard_algIso_four_one`..`four`: exact Table
     `tab:class` counts for $m = 4, 1 \le d \le 4$ (using half-trace duality
     `halfTraceBilin` for $m = d = 4$).
   - `nondegOrbitCount_five_one`, `nondegOrbitCount_five_two`, `natCard_algIso_five_two`,
     `nondegOrbitCount_six_one`, `natCard_algIso_six_one`: exact Table `tab:class` counts for
     $(5, 1)$, $(5, 2)$, and $(6, 1)$.

10. **`Papers.arxiv_2510_05848.DimFiveOrbitClassification`** (Table `\label{tab:class}` row
    `(8, 5, 3)`):
    - `dimFiveRep`, `dimFiveSubspace`, `dimFiveSCBound`, `natCard_generalLinearGroup_five`: $16$
      explicit representatives in $\Lambda_5$, stabilizer bounds, and $|\mathrm{GL}(5,
      \mathbb{F}_2)| = 9{,}999{,}360$.
    - `dimFive_orbit_classification`, `nondegOrbitCount_five_three`,
      `natCard_primitiveAlgIso_five_three`, `natCard_algIso_five_three`: exact orbit sizes,
      complete partition of all $6{,}304{,}780$ $3$-dimensional nondegenerate subspaces of
      $\Lambda_5$, and Table `tab:class` counts (`18` total, `16` primitive).

11. **`Papers.arxiv_2510_05848.LambdaSixOrbitClassification`** (Table `\label{tab:nondeg}` and
    Table `\label{tab:class}` row `(8, 6, 2)`):
    - `lambdaSixNondegOrbitRep`, `lambdaSixNondegOrbit_rankSeq`, `lambdaSixNondegOrbit_card`,
      `lambdaSixNondegOrbit_partition`: explicit representatives, ascendant rank sequences, exact
      orbit sizes, and complete partition of all $168{,}732{,}256$ $2$-dimensional nondegenerate
      subspaces of $\Lambda_6$ across $C_1, \dots, C_8$.
    - `nondegOrbitCount_six_two`, `natCard_primitiveAlgIso_six_two`, `natCard_algIso_six_two`:
      Table `tab:class` row `(8, 6, 2)` (`9` total, `8` primitive).
