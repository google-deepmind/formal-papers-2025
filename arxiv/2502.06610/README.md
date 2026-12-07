# The Category of Atomic Monoids: Universal Constructions and Arithmetic Properties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2502.06610v1` by Federico Campanini, Laura Cossu, and Salvatore
Tringali, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero external axioms or unproved assumptions.

## Formalization Notes

- **Title**: *The Category of Atomic Monoids: Universal Constructions and Arithmetic Properties*
- **Authors**: Federico Campanini, Laura Cossu, Salvatore Tringali
- **Source**: `arXiv:2502.06610v1`

None.

## Source & Attribution

- **Title**: *The Category of Atomic Monoids: Universal Constructions and Arithmetic Properties*
- **Author(s)**: Federico Campanini, Laura Cossu, Salvatore Tringali
- **Copyright**: Copyright © 2025 Federico Campanini, Laura Cossu, Salvatore Tringali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06610 (`arXiv:2502.06610v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark claim, example, lemma, proposition, and theorem in `arXiv:2502.06610v1` is
formalized under standard Lean axioms across `PaperLib/Algebra/MonoidFactorization/Noncommutative.lean`
(reusable ordered factorization theory for general noncommutative multiplicative monoids) and seven
modules in `Papers/arxiv_2502_06610/` (exported via `Papers/arxiv_2502_06610.lean`):

1. **`PaperLib.Algebra.MonoidFactorization.Noncommutative`**:
   - Ordered atomic factorizations (`Monoid.AtomicFactorization`), canonical evaluation maps
     (`Monoid.atomicFactorizationMap`), factorization sets (`Monoid.atomicFactorizationsOf`),
     length sets (`Monoid.lengthSet`), systems of length sets (`Monoid.lengthSetSystem`,
     `Monoid.posLengthSetSystem`), and unions of length sets (`Monoid.unionOfLengthSets`).
   - Noncommutative factorization and cancellation classes (`Monoid.IsAtomicMulMonoid`,
     `Monoid.IsAcyclicMonoid`, `Monoid.IsUnitCancellativeMonoid`), Dedekind-finiteness, isomorphism
     invariance, `FreeMonoid` and `Group` instances, and unit/atom/atomicity characterizations for
     equivariant submonoid closures (`Monoid.isAtomicMulMonoid_submonoidClosure_union`).
2. **`Papers.arxiv_2502_06610.Defs`** (Section 3):
   - The category `AtoMon` of atomic multiplicative monoids and atom-preserving monoid
     homomorphisms, unit and atom preservation/reflection (`AtoMon.Hom.isUnit_map_iff`,
     `AtoMon.Hom.irreducible_map_iff`, `AtoMon.Hom.not_isUnit_not_irreducible_map`), and the
     faithful isomorphism-reflecting inclusion `AtoMon.incl : AtoMon ⥤ MonCat`.
3. **`Papers.arxiv_2502_06610.Category`** (Sections 2.2 & 3):
   - The power monoid `PowerFinsetInt` of nonempty finite subsets of `ℤ` under setwise addition
     (atomic and unit-cancellative, yet not cancellative).
   - Non-fullness of `AtoMon.incl` via proper numerical monoids (`AtoMon.incl_not_full`),
     monomorphism characterization via injectivity on atoms and units (`AtoMon.mono_iff`), initial
     and terminal objects (`AtoMon.initialObjIsInitial`, `AtoMon.terminalObjIsTerminal`), absence
     of a zero object (`AtoMon.not_hasZeroObject`), non-equivalence of submonoids and subobjects
     (`AtoMon.no_hom_natClosureTwoThree_to_nat`), and the free-atom adjunction
     (`AtoMon.freeAdjunction : AtoMon.freeFunctor ⊣ AtoMon.atomFunctor`).
4. **`Papers.arxiv_2502_06610.Coproducts`** (Section 4):
   - Index-block decompositions (`IsIndexBlockDecomp`) and uniqueness up to reduction, unit and
     atom characterizations in the free product `Monoid.CoprodI`, atomicity
     (`isAtomicMulMonoid_coprodI`), categorical coproducts in `AtoMon` coinciding with `MonCat`
     (`AtoMon.coprodCofanIsColimit`, `AtoMon.inclMapCoprodCofanIsColimit`,
     `AtoMon.instHasCoproducts`), failure of `AtoMon.atomFunctor` to preserve binary coproducts or
     admit a right adjoint (`AtoMon.not_preservesBinaryCoproducts_atomFunctor`,
     `AtoMon.not_isLeftAdjoint_atomFunctor`), and preservation of acyclicity,
     unit-cancellativity, and cancellativity (`isAcyclicMonoid_coprodI`,
     `isUnitCancellativeMonoid_coprodI`, `isCancelMul_coprodI`).
5. **`Papers.arxiv_2502_06610.CoproductLengths`** (Section 4):
   - Explicit formulas for length sets (`lengthSet_coprodI`, `AtoMon.lengthSet_coprodObj`), systems
     of non-zero length sets over the index language `coprodIndexLanguage`
     (`posLengthSetSystem_coprodI`, `AtoMon.posLengthSetSystem_coprodObj`), and unions of length
     sets containing a positive integer `k` (`unionOfLengthSets_coprodI`,
     `AtoMon.unionOfLengthSets_coprodObj`).
6. **`Papers.arxiv_2502_06610.Products`** (Section 5):
   - Atoms of direct products, atomicity of finite direct products (`isAtomicMulMonoid_pi`),
     non-atomicity of `∀ _ : ℕ, Multiplicative ℕ` (`not_isAtomicMulMonoid_pi_multNat`), the
     product submonoid `prodSubmonoid` generated by all-unit and all-atom tuples, categorical
     products in `AtoMon` (`AtoMon.prodFanIsLimit`, `AtoMon.instHasProducts`), preserved
     cancellation classes, and componentwise intersection formulas for length sets, systems of
     length sets, and unions of length sets (`lengthSet_prodSubmonoid`,
     `lengthSetSystem_prodSubmonoid`, `unionOfLengthSets_prodSubmonoid`).
7. **`Papers.arxiv_2502_06610.EqualizersAndCoequalizers`** (Section 6):
   - Explicit coequalizers (`AtoMon.coequalizerCoforkIsColimit`, `AtoMon.instHasCoequalizers`),
     equalizers (`AtoMon.equalizerForkIsLimit`, `AtoMon.instHasEqualizers`), and pullbacks
     (`AtoMon.pullbackConeIsLimit`, `AtoMon.instHasPullbacks`).
8. **`Papers.arxiv_2502_06610.Completeness`** (Section 6 & Section 3):
   - Explicit pushouts (`AtoMon.pushoutCoconeIsColimit`, `AtoMon.instHasPushouts`), cocompleteness
     and creation/preservation of all small colimits by `AtoMon.incl` (`AtoMon.instHasColimits`,
     `AtoMon.instPreservesColimitsIncl`, `AtoMon.instCreatesColimitsIncl`,
     `AtoMon.inclColimitIso`), epimorphism and pullback monomorphism characterizations
     (`AtoMon.epi_iff_epi_incl`, `AtoMon.isPullback_id_iff_injective_atoms_units`), completeness
     (`AtoMon.instHasLimits`), and non-preservation of limits by `AtoMon.incl`
     (`AtoMon.not_preservesTerminal_incl`, `AtoMon.not_preservesBinaryProducts_incl`,
     `AtoMon.not_preservesLimits_incl`).
