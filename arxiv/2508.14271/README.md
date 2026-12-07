# Pure Data Spaces (`arXiv:2508.14271v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algebraic structures, theorems, tables,
figures, and examples in:

- **Saul Youssef**, *"Pure Data Spaces"*, `arXiv:2508.14271v1` (`cs.DC`, `math.LO`, August 2025).

## Source & Attribution

- **Title**: *Pure Data Spaces*
- **Author(s)**: Saul Youssef
- **Copyright**: Copyright © 2025 Saul Youssef (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14271 (`arXiv:2508.14271v1`); arXiv cs.DC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, lemmas, figures (Figures 1–8), and tables (Tables 1–3) across
Sections 1–16 of `arXiv:2508.14271v1` are formalized inside
`namespace Papers.arxiv_2508_14271` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), reusing canonical `Mathlib` (`FreeMonoid`, `Quaternion`,
`GaussianInt`, `ZMod`, `Matrix`, `NNRat`, `Finset`), `TauCeti` (`TauCeti.CayleyDickson`), and
`PaperLib` (`Group.HallGroup`) carriers and theorems. Where the literal unrestricted claim of
Theorem 6.1 (`space.tex`, lines 454–456) and several prose edge cases fail in full generality,
both directions of the unrestricted claim are formally refuted by zero-`sorry` standard-Lean-axioms
counterexamples alongside sharp repaired characterizations (see `## Formalization Notes`); all
concrete field results in Sections 10.1, 11, and 14 are proved directly.

In Section 10.3 (Figure 5), all nine rows of the organic numbers table are formalized:
`is a` ($\mathbb{N}$), `is a b` with $ab = ba = ()$ ($\mathbb{Z}$), `sort` ($\mathbb{N}^2$ with
bisymmetric matrices $\mathrm{Mat}_{2\times 2}^{\mathrm{sym}}(\mathbb{N})$), `sort` with $bb = b$
(`NatBoolSort`, $\mathbb{N} \times \mathbb{B}$) and $bb = ()$ (`NatZMod2Sort`,
$\mathbb{N} \times \mathbb{Z}_2$), `sort` with GCD reduction, `is a b c d` with pair reductions
($\mathbb{Z}[i]$), and the Cayley–Dickson tower on 8, 16, and 32 atoms yielding integer quaternions
$\mathbb{H}_{\mathbb{Z}}$ (`Quaternion ℤ`), non-associative integer octonions
$\mathbb{O}_{\mathbb{Z}}$ (`OctonionZ`), and non-associative integer sedenions
$\mathbb{S}_{\mathbb{Z}}$ with zero divisors (`SedenionZ`) acting by additive left-multiplication
homomorphisms. In Section 10.1 and Section 11, the $\mathrm{rem}(p, q)$ family, its specializations,
both reductive and unrestricted subspace classifications of $(\mathbb{N}, +)$
(`nat_subspace_classification`, `nat_subspace_unrestricted_classification`), the complete field
classification across all $\mathrm{rem}(p, q)$ (`isFieldSpace_remSpaceOp_iff`), and the commuting
sequence-space construction of $\mathbb{Q}_{\ge 0}$ (`qRationalSpaceOp`,
`qRationalSpaceCarrierEquiv`) are proved.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sections 2–4, 15 (Table 3), 16 (*Foundation*, *Genesis*, *Definitions*, *Glossary*) | `Papers/arxiv-2508.14271/Foundation.lean` | `Coda`, `PureData`, `Context`, `ContextEquiv`, `ConfluentContext`, `IsFixedPoint`, `IsAtom`, `IsAtomic`, `IsInvariant`, `choice1Context_collapse`, `genesisContext_isAtom`, `choice3_unbounded_growth`, `extendContext_le_and_eval`, `LangExpr`, `langContext`, `contextEqTest`, `defExtendContext`, `glossary_primitives_eval`, `glossary_extended_eval`, `sortOp`, `pureDataCount`, `BoundedPureData`, `card_boundedPureData`, `table3_pureDataCount_values`, `table3_pureDataCount_w2_d3` |
| Sections 5, 6, 6.1 (*Global Structure*, *Spaces*, *Morphisms*) | `Papers/arxiv-2508.14271/Spaces.lean` | `DataOp`, `DataOp.add_mul_right_distrib`, `DataOp.IsIdempotent`, `DataOp.IsInvolution`, `DataOp.IsAlgebraic`, `DataOp.IsDistributive`, `DataOp.IsAssociative`, `binOp_assoc_iff_isAssociative_of_idempotent`, `binOp_assoc_not_isAssociative_counterexample`, `IsSpace`, `isSpace_iff_idempotent_and_eq5`, `SpaceCarrier`, `spaceCarrierMonoid`, `isSpace_boolDataOp`, `isSpace_apDataOp_of_idempotent`, `isSpace_mul_of_comm`, `IsMorphism`, `morphAdd`, `IsHomomorphism`, `isHomomorphism_iff_apply`, `isSpace_iff_eq7_of_idempotent`, `isSpace_of_idempotent_homomorphism`, `eq7_not_isSpace_counterexample`, `eq7_distinct_codomain_counterexample` |
| Sections 6.2, 6.3 (*Spaces are Semirings*, *Isomorphic Spaces*, Figure 1) | `Papers/arxiv-2508.14271/Semirings.lean` | `DataSemiring`, `IsDataSubsemiring`, `Endo`, `Endo.dataSemiring`, `pass_endo_semiring_eq_global`, `Endo.one_eq_zero_iff_const`, `Endo.subspace_properties`, `Endo.constant_properties`, `Endo.constantEquivSpaceCarrier`, `Endo.hom_properties`, `Endo.isHom_iff_both_distrib`, `Endo.isUnitEndo_iff_isUnit`, `Endo.central_properties`, `Endo.IsAutCentral`, `Endo.autCentral_properties`, `central_zero_not_central_zmod2`, `autCentral_subsemiring_nat`, `Endo.idempotent_order_properties`, `IsNeutralSpace`, `neutralSpace_properties`, `isNeutralSpace_pass_nat`, `IsSemilatticeSpace`, `distributiveSpace_add_and_hom_iff`, `IsMonomorphism`, `IsEpimorphism`, `SpaceIso`, `spaceIso_endomorphism_semiring_iso` |
| Sections 6.4, 6.5, 6.6 (Theorem 6.1), 7, 8, 9 (*Semialgebras*, *Substructures*, *Fields*, *Plan*, `pass`, `null`) | `Papers/arxiv-2508.14271/Substructures.lean` | `Semialgebra`, `CentralSemialgebra`, `AutCentralSemialgebra`, `natAutCentralSemialgebra`, `intAutCentralSemialgebra`, `subspace_morphism_lifting`, `isSubspace_mul_of_comm`, `subspace_hom_descent`, `subspace_unit_descent`, `quotientSubspace`, `quotientSubspace_properties`, `quotientSubspace_factorization_mono`, `IsFieldSpace`, `isFieldSpace_of_isSimpleGroup`, `theorem6_1_forward_infinite_counterexample`, `isFieldSpace_hom_injective_and_unit`, `not_isFieldSpace_exists_nonunit_hom`, `quotientSubspace_eq_one_not_unit_counterexample`, `atomsDataOp`, `apConstA_isA_comparison`, `isA_spaceIso_isA`, `pass_space_properties`, `pass_isUnitEndo_iff_bijective`, `pass_isCentral_eq_one`, `pureData_perm_invariant_iff_replicate`, `passStar_add_distrib`, `passHomEquivCodaFun`, `null_space_properties` |
| Sections 10.1–10.2 (*Organic Numbers*: `is a`, `rem(p, q)`, Figure 4, `is a b`) | `Papers/arxiv-2508.14271/OrganicNumbers.lean` | `isAtomSpace_properties`, `replicateAtomEquiv`, `natAddMonoidEndEquiv`, `remSubspace`, `isSpace_remSpaceOp`, `remSubspace_figure4_examples`, `proseRemFormula_counterexample`, `nonReductiveNatSubspace_counterexample`, `nat_subspace_classification`, `nat_subspace_unrestricted_classification`, `zmodAddMonoidEnd_isUnit_iff_prime`, `isFieldSpace_zmod_iff_prime`, `isFieldSpace_remSpaceOp_iff`, `n2_projections_and_length_subspaces`, `intAddMonoidEndEquiv`, `isUnit_matrix2_nat_iff`, `symMatrix2NatEquiv`, `NatBoolSort` (`natBoolBlockDiagEquiv`), `NatZMod2Sort` (`natZMod2BlockDiagEquiv`), `gcdReduce`, `gcdReduce_not_space_counterexample` |
| Section 10.3 (*Higher Organic Numbers*, Figure 5) & Section 11 (*Rationals* `ℚ≥0`) | `Papers/arxiv-2508.14271/HypercomplexAndRationals.lean` | `natPiAddMonoidEndMatrixEquiv`, `intPiAddMonoidEndMatrixEquiv`, `gaussianIntMatrixEquiv`, `quaternionIntMatrixHom`, `octonionZMatrixMap`, `octonionZ_non_associative`, `sedenionZMatrixMap`, `sedenionZ_non_associative_and_zero_divisors`, `literalQRule_not_preserve_value_counterexample`, `qToNNRat_add_and_norm`, `qRationalSpaceOp`, `qRationalSpaceCarrierEquiv`, `nnratAddMonoidEndEquiv`, `nnratMulHom_isUnit_iff`, `theorem6_1_converse_counterexample`, `nnrat_not_field_all_hom_unit`, `not_isFieldSpace_piNat`, `nnrat_no_nontrivial_hom_subspace` |
| Sections 12, 13, 14 (*Number Sequences*, *Sets*, Figure 6, *Bool*, Table 1) | `Papers/arxiv-2508.14271/SequencesSetsBool.lean` | `seqSpaceOp`, `isSpace_seqSpaceOp`, `innerOp`, `isEndomorphism_innerOp`, `isSpace_innerOp`, `sumSeqOp_eq_innerOp`, `seqNat_subspaces_and_eq12`, `sortSeqOp_and_minSeqOp_space_properties`, `seriesLast2_fibonacci`, `FirstSet`, `firstIsABCOp`, `isSpace_firstIsABCOp`, `not_isDistributive_firstIsABCOp`, `firstIsABCCarrierEquiv`, `firstSet_properties`, `firstSet_hom_iff`, `firstSet_map_one_not_hom_counterexample`, `FinsetUnion`, `finsetUnion_semilattice_properties`, `finsetUnion_hasse_order`, `finsetUnionAut_bijective`, `finsetUnion_central_iff_equivariant`, `finsetUnion_all_units_card`, `BoolData`, `BoolEndo`, `boolSpaceCarrierEquiv`, `boolEndo_table1`, `boolSpace_properties`, `boolDataOp_pass_properties`, `isFieldSpace_boolData`, `evenOddDataOp_two_elem_not_iso_bool`, `twoElemSpace_classification` |
| Section 14.1 (*Boolean Sequences* ${\mathbb L}_1, {\mathbb L}_2$, Figure 7, Table 2, `(is a b) ≅ 𝕃`) | `Papers/arxiv-2508.14271/BooleanSequences.lean` | `L1Elem`, `L1Endo`, `l1Endo_predicates_iff_endo`, `l1_figure7_counts`, `l1_figure7_inclusions`, `l1_positive_subsemiring`, `l1_positive_not_dataSubsemiring`, `L2Elem`, `l2_card_and_endo_card`, `l2_table2`, `l2_inner_not_homomorphism`, `l2_inner_pos_swap_comm`, `isABSpaceIsoBoolSeq`, `isABCarrierEquivSeqBool` |

## Formalization Notes

During formalization of `arXiv:2508.14271v1` (`space.tex`), the
following mathematical hypotheses and edge cases were identified and formalized alongside compiling
counterexamples and repaired characterizations:

1. **Confluence Requirement and Fixed-Point Atoms for Uniqueness of Invariant Data (Section 2, `space.tex`, lines 104–106)**:
   A context $\delta$ is defined as an arbitrary partial function `Coda → Option PureData`, with
   $A \overset{\delta}{=} B$ the congruence generated by $c \sim \delta(c)$. When $\delta$ has an
   overlapping redex, two distinct invariant sequences can become equivalent
   (`Papers.arxiv_2508_14271.nonConfluentContext_counterexample`). For confluent normalizing
   contexts (`ConfluentContext`, instantiated on `emptyContext`, `genesisContext`, and the
   non-fixed-point computational context `passExtendContext` as well as fixed-point-only contexts
   `IsFixedPointOnlyContext`), context equivalence coincides with normal-form equality and
   uniqueness of invariant data (`Papers.arxiv_2508_14271.ConfluentContext.invariant_contextEquiv_iff_eq`),
   coda component equality holds for invariant fixed points
   (`Papers.arxiv_2508_14271.ConfluentContext.coda_contextEquiv_iff_left_right`), and atom
   cancellation holds for concatenation-preserving confluent contexts
   (`Papers.arxiv_2508_14271.ConfluentContext.atom_append_cancel_iff`). By contrast, for a
   non-fixed-point atom $a$ merely equivalent to a fixed point (such as `(pass () : (:)) =_δ (:)`
   in `passExtendContext`), $a^L$ and $b^L$ need not be equivalent
   (`Papers.arxiv_2508_14271.nonFixedAtom_left_ne_counterexample`).

2. **Idempotence in Induced Associativity and Equation (7) (Section 5, lines 276–277; Section 6.1, lines 327–331)**:
   - Associativity of $X \ast_A Y = A : (X\ Y)$ is equivalent to `DataOp.IsAssociative A` when $A$
     is idempotent (`Papers.arxiv_2508_14271.binOp_assoc_iff_isAssociative_of_idempotent`),
     whereas the non-idempotent shift $x \mapsto x + 1$ on $(\mathbb{N}, +)$ induces an associative
     binary operation while failing `DataOp.IsAssociative`
     (`Papers.arxiv_2508_14271.binOp_assoc_not_isAssociative_counterexample`).
   - Any idempotent homomorphism $S \xrightarrow{U} T$ between arbitrary spaces is a space
     (`Papers.arxiv_2508_14271.isSpace_of_idempotent_homomorphism`).
   - Equation (7), $U \cdot (f \oplus_S g) = U \cdot ((U \cdot f) \oplus_S (U \cdot g))$, characterizes
     spaces among *idempotent endomorphisms* $U$ of $S$ ($T = S$,
     `Papers.arxiv_2508_14271.isSpace_iff_eq7_of_idempotent`). When $T = S$, idempotence is
     necessary (`Papers.arxiv_2508_14271.eq7_not_isSpace_counterexample`); when $S \neq T$,
     literal Equation (7) with $\oplus_T$ can fail even when $U$ is an idempotent space and a
     morphism $S \to T$ (`Papers.arxiv_2508_14271.eq7_distinct_codomain_counterexample`).

3. **Centrality, `CentralSemialgebra`, and Unit Endomorphisms vs. Unit Homomorphisms (Section 6.2, lines 372–374; Section 6.4, lines 416–418; Section 10.2–10.3, lines 615–688; Section 13, line 820; Section 14, line 876)**:
   - Because `Endo.IsUnitEndo` encompasses all bijections of `SpaceCarrier S`
     (`Papers.arxiv_2508_14271.Endo.isUnitEndo_iff_bijective_on_carrier`), on any non-constant
     space a transposition moving $S : ()$ is a unit endomorphism failing to commute with $0_S$.
     Hence $0_S$ is literally `Endo.IsCentral` — and `{f | Endo.IsCentral hS f ∧ Endo.IsHom hS f}`
     is an `IsDataSubsemiring` — if and only if $S = \mathrm{const}\ K$ is a 1-element constant
     space (`Papers.arxiv_2508_14271.Endo.central_properties`, concretely refuted on
     `Multiplicative (ZMod 2)` in `Papers.arxiv_2508_14271.central_zero_not_central_zmod2`).
     Moreover, in `bool`, the unit involution `NOT` commutes with both `ID` and `NOT`, so both `ID`
     and `NOT` are central endomorphisms (`Papers.arxiv_2508_14271.boolSpace_properties`), while
     `ID` is the unique central homomorphism.
   - Similarly, on any space with $|\mathrm{SpaceCarrier}\ S| \ge 3$ only $1_S$ commutes with all
     unrestricted unit endomorphisms (`Papers.arxiv_2508_14271.pass_isCentral_eq_one`,
     `Papers.arxiv_2508_14271.centralSemialgebra_eq_one_of_three`,
     `Papers.arxiv_2508_14271.finsetUnion_all_units_card`), so literal `CentralSemialgebra` is
     non-trivial only on spaces of size $\le 2$ (`Papers.arxiv_2508_14271.nullCentralSemialgebra`).
     Restricting to **unit homomorphisms** (automorphisms, `Papers.arxiv_2508_14271.Endo.IsAutCentral`)
     recovers Section 6.2 Bullet 5 non-degenerately (`Papers.arxiv_2508_14271.Endo.autCentral_properties`,
     witnessed on `Multiplicative ℕ` in `Papers.arxiv_2508_14271.autCentral_subsemiring_nat`) as
     well as `AutCentralSemialgebra` (`Papers.arxiv_2508_14271.natAutCentralSemialgebra`,
     `Papers.arxiv_2508_14271.intAutCentralSemialgebra`) and all intended symmetry groups:
     $\{\pm 1\}$ on $\mathbb{Z}$ (`Papers.arxiv_2508_14271.intAddMonoidEnd_comm_swap`),
     $\mathrm{GL}_2(\mathbb{N}) = \{I, \mathrm{swap}\}$ and $\mathrm{Mat}_{2\times 2}^{\mathrm{sym}}(\mathbb{N})$
     on `sort · N₂` (`Papers.arxiv_2508_14271.isUnit_matrix2_nat_iff`,
     `Papers.arxiv_2508_14271.mem_symMatrix2NatSubsemiring_iff_central`), $\mathbb{Z}[i]$ on $N_4$
     (`Papers.arxiv_2508_14271.gaussianIntMatrixEquiv`), and $S_3$ (order 6) on
     `FinsetUnion (Fin 3)` (`Papers.arxiv_2508_14271.finsetUnionAut_bijective`,
     `Papers.arxiv_2508_14271.finsetUnion_central_iff_equivariant`).

4. **Unit Descent, Quotient Identity $S / h = S$, and Field Spaces (Section 6.5, `space.tex:430`; Section 6.6, Definition 6 & Theorem 6.1, `space.tex:454`; Section 11, `space.tex:749`)**:
   - `Papers.arxiv_2508_14271.subspace_unit_descent` proves that a unit $u$ of $S$ literally
     forming an endomorphism of $s$ forces $s = 1_S$, whereas commuting units descend via $s \cdot u \cdot s$.
   - $S / h = 1_S$ is equivalent to injectivity of $h$ on `SpaceCarrier S`
     (`Papers.arxiv_2508_14271.quotientSubspace_properties`), which on infinite spaces does not
     imply $h$ is a unit (`Papers.arxiv_2508_14271.quotientSubspace_eq_one_not_unit_counterexample`).
   - Both unweakened directions of Theorem 6.1 (`space.tex:454`, `arXiv:2508.14271v1`) fail in general `Endo` / `IsFieldSpace` terms:
     - Forward direction: `Papers.arxiv_2508_14271.theorem6_1_forward_infinite_counterexample`
       constructs a non-constant non-unit homomorphism on Hall's countable locally finite infinite
       simple group `Group.HallGroup`, where `DataOp.pass` satisfies `IsFieldSpace`
       (`Papers.arxiv_2508_14271.isFieldSpace_of_isSimpleGroup`); adding `Finite (SpaceCarrier S)`
       repairs the forward implication (`Papers.arxiv_2508_14271.isFieldSpace_hom_injective_and_unit`,
       giving injectivity and $S / h = 1_S$ in general, and unit when `Finite (SpaceCarrier S)`).
     - Converse direction: `Papers.arxiv_2508_14271.theorem6_1_converse_counterexample` shows that
       on `DataOp.pass : DataOp (Multiplicative ℚ≥0)`, every non-constant `Endo.IsHom` is an
       `Endo.IsUnitEndo`, yet `¬ IsFieldSpace` due to the non-homomorphic sign subspace
       `nnratSignEndo` (whereas `Papers.arxiv_2508_14271.nnrat_no_nontrivial_hom_subspace` shows
       there are no nontrivial *homomorphic* subspaces, and
       `Papers.arxiv_2508_14271.not_isFieldSpace_exists_nonunit_hom` repairs the converse when the
       proper non-constant subspace is itself a homomorphism).
     - Downstream impact: all concrete Section 10.1, 11, and 14 field results are proved directly
       without invoking the unrestricted Theorem 6.1.

5. **Subspaces of $(\mathbb{N}, +)$, Inline $\mathrm{rem}(p, q)$ Formula, and Field Subspaces (Section 10.1, lines 593–595 & Figure 4)**:
   - Equation (10) (`while n >= p, q: remove p from n`) computes `remSubspace p q n`, matching Figure 4
     (`Papers.arxiv_2508_14271.remSubspace_figure4_examples`), whereas the inline expression
     $\min(n \bmod p, q - 1)$ on line 593 differs at $(1, 4, 2)$ and fails the space equation at
     $(3, 2)$ (`Papers.arxiv_2508_14271.proseRemFormula_counterexample`).
   - Without the reductive hypothesis $s(n) \le n$, $(\mathbb{N}, +)$ admits non-reductive subspaces
     such as $s(n) = 2$ ($n$ even), $3$ ($n$ odd)
     (`Papers.arxiv_2508_14271.nonReductiveNatSubspace_counterexample`);
     `Papers.arxiv_2508_14271.nat_subspace_unrestricted_classification` classifies all subspaces
     of $(\mathbb{N}, +)$ up to congruence/idempotent-equivalence and space isomorphism with
     $\mathrm{rem}(p, q)$ ($1 \le p \le q$, with $p = q = 1$ giving all constants), while
     `Papers.arxiv_2508_14271.nat_subspace_classification` classifies all reductive subspaces
     ($s(n) \le n$).
   - Across all $1 \le p \le q$, `Papers.arxiv_2508_14271.isFieldSpace_remSpaceOp_iff` proves that
     $\mathrm{rem}(p, q)$ is a field space iff $(p, q) = (1, 1)$, $(p, q) = (1, 2)$
     (`Papers.arxiv_2508_14271.isFieldSpace_remSpaceOp_one_two`, a non-constant 2-element field
     subspace isomorphic to `BoolData`), or $p = q$ with $p$ prime
     (`Papers.arxiv_2508_14271.isFieldSpace_zmod_iff_prime`).

6. **Section 10.2–10.3 & Section 11 — `sort` + $bb$ Subspace, Mediant GCD Reduction, and $q$-Atom Rules (lines 656–660, 725–746, Figure 5)**:
   - Line 656 defines `sort` with $bb \mapsto b$ (`NatBoolSort`, $\mathbb{N} \times \mathbb{B}$,
     `Papers.arxiv_2508_14271.natBoolBlockDiagEquiv`), whereas Figure 5 Row 4 writes $bb = ()$ with
     $\mathbb{N} \times \mathbb{Z}_2$ (`NatZMod2Sort`,
     `Papers.arxiv_2508_14271.natZMod2BlockDiagEquiv`); both are formalized.
   - `gcdReduce` is idempotent (`Papers.arxiv_2508_14271.gcdReduce_idempotent`,
     `Papers.arxiv_2508_14271.gcdReduce_coprime`) but fails the space equation under mediant
     addition (`Papers.arxiv_2508_14271.gcdReduce_not_space_counterexample`).
   - The literal Section 11(a) rewrite rules $(q\ A\ B : B) \mapsto (q\ A : B)$ and
     $(q\ A : A\ B) \mapsto (q\ A : B)$ (lines 729–730) subtract numerator/denominator rather than
     dividing by $\gcd$, altering rational values
     (`Papers.arxiv_2508_14271.literalQRule_not_preserve_value_counterexample`); GCD division
     `qReduce` preserves both $\gcd$ and rational values (`Papers.arxiv_2508_14271.qToNNRat_add_and_norm`),
     and the commuting sequence-space operators `qSeqAddOp`, `qSeqNormOp`, `qSeqNorm0Op` construct
     `qRationalSpaceOp` with `SpaceCarrier qRationalSpaceOp ≃* Multiplicative ℚ≥0`
     (`Papers.arxiv_2508_14271.qRationalSpaceCarrierEquiv`).

7. **Section 12–14 & Section 16 (`inner`, `first · (is a b c)`, `once`, `bool` in `pass`, 2-Element Spaces, $\mathbb{L}_1$ Positive Endomorphisms, and $\mathbb{L}_2$ Inner Endomorphisms)**:
   - `Papers.arxiv_2508_14271.isSpace_innerOp` requires $S \cdot f = f \cdot S$ (satisfied whenever
     $f$ is a subspace of $S$).
   - On `FreeMonoid Coda`, `S₁ = first · (is a b c)` (`Papers.arxiv_2508_14271.firstIsABCOp`,
     `space.tex:802`) is a space with carrier monoid-isomorphic to `FirstSet (Fin 3)`
     (`Papers.arxiv_2508_14271.firstIsABCCarrierEquiv`), but is not distributive
     (`Papers.arxiv_2508_14271.not_isDistributive_firstIsABCOp`, since `first · (is a b c) : (a b) = a ≠ a b`).
     Moreover, on `FirstSet (Fin 3)` (`space.tex:804`), fixing $()$ is necessary for a non-constant
     endomorphism to be a homomorphism, but not sufficient
     (`Papers.arxiv_2508_14271.firstSet_map_one_not_hom_counterexample`,
     `Papers.arxiv_2508_14271.firstSet_hom_iff`).
   - In Section 16 Glossary (lines 1062–1063), literal single-atom distribution for `once` coincides
     with `isOp` (`Papers.arxiv_2508_14271.onceGlossaryLiteral_ne_onceOp_counterexample`), whereas
     Section 13 (`sort · once · (is a b c)`) deduplicates via `onceOp`.
   - In Section 8 (`space.tex:538`) and Section 14 (`space.tex:827–828`), `boolDataOp` is algebraic
     and a semilattice space and is not distributive / not a homomorphism of `pass`, nor is it
     central or automorphism-central in `Endo pass` (a coda-swapping automorphism moving `(:)`
     fails to commute with `boolDataOp`; `Papers.arxiv_2508_14271.boolDataOp_pass_properties`).
     Furthermore, on `PureData`, `evenOddDataOp` (parity of sequence length) is a second
     non-isomorphic 2-element space (`Papers.arxiv_2508_14271.evenOddDataOp_two_elem_not_iso_bool`),
     and `Papers.arxiv_2508_14271.twoElemSpace_classification` proves every 2-element space is
     monoid-isomorphic to `BoolData` or `Multiplicative (ZMod 2)` (with `BoolData` uniquely
     characterized by $f \oplus f = f$).
   - On $\mathbb{L}_1$ (line 902), the 8 positive endomorphisms are closed under $\oplus$ and $\cdot$
     (`Papers.arxiv_2508_14271.l1_positive_subsemiring`) but do not contain $0_{\mathbb{L}_1}$ or
     $1_{\mathbb{L}_1}$ and hence do not form a unital `IsDataSubsemiring`
     (`Papers.arxiv_2508_14271.l1_positive_not_dataSubsemiring`).
   - On $\mathbb{L}_2$ (line 913), the 8 inner endomorphisms in Table 2 depend solely on the `(:)`
     count and commute with $b$-atom position swap `TF ↔ FT`
     (`Papers.arxiv_2508_14271.l2_inner_pos_swap_comm`), but because $\mathbb{L}_2$ truncates
     sequences to length $\le 2$ and each inner endomorphism returns one $b$-atom, none preserves
     `L2Elem.mul` or commutes with $b$-atom negation `l2AtomNot`
     (`Papers.arxiv_2508_14271.l2_inner_not_homomorphism`).
