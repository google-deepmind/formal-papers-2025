# One Generator Algebras over Perfect Fields (`arXiv:2512.20187v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohamad Maassarani**, *One generator algebras over perfect fields*
(`arXiv:2512.20187v1`, listed in arXiv metadata as *One generator algebras*).

All definitions, propositions, corollaries, and theorems in Sections 1–3 of `arXiv:2512.20187v1`
are formalized and proved in `namespace Papers.arxiv_2512_20187` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

## Formalization Notes

Source: Mohamad Maassarani, *One generator algebras over perfect fields* (`arXiv:2512.20187v1`,
https://arxiv.org/abs/2512.20187).

The formalization makes several standard nontriviality and positivity boundary conventions explicit
where the source text implicitly excludes degenerate zero-ring or `n ≤ 1` cases:

- **Proposition 2.3** (`wreathToRingAutMonoidHom_injective`, `wreathToAlgAutMonoidHom_injective`):
  Adds `[Nontrivial B]` so that the wreath-product homomorphism `Θ : Aut(B) ≀ S_n →* Aut(B^n)` is
  injective (for the zero ring `B = 0`, `Aut(B^n)` is trivial while `S_n` is nontrivial for
  `n ≥ 2`).
- **Theorem 3.3** (`oneGenAlgebra_structure`): Adds `[Nontrivial A]` to exclude the zero algebra
  `A = 0 ≃ K[X]/(1)`, matching the paper's model algebras `OneGenModel L n` which have `k ≥ 1` and
  positive top exponents.
- **Proposition 3.4(2)** (`nonempty_algEquiv_adjoinRoot_X_pow_iff`): Adds `0 < n` and `0 < m` to
  exclude the zero ring `L[X]/(X^0)` (which is isomorphic to `L'[X]/(X^0)` regardless of whether
  `L ≃ₐ[K] L'`). Part 1 (`isIdempotentElem_adjoinRoot_X_pow_eq_zero_or_one`) is proved for all
  `n : ℕ`.
- **Section 3.2 (`1 ≤ n` and `2 ≤ n` boundary conventions)**:
  - In **Propositions 3.7, 3.8, Corollary 3.9, and Proposition 3.13** (`aut_root_eq_sum_pos`,
    `existsUnique_aut_root_eq`, `autEquivProd`, `toMatrix_autTruncPoly_eq_fromBlocks`,
    `starParamMulEquivAut`, `starParamMulEquivGn`, `autEquivProd_relAutConjAction`), the
    parameterization of `Aut_L(L[X]/(X^n))` by `Lˣ × L^{n-2}` and the block-matrix form
    `1 ⊕ A(λ)` carry the explicit hypothesis `2 ≤ n`. The `n = 1` case (`L[X]/(X) ≃ L`) is handled
    separately by `autTruncPolyOneUnique`, while `autSubmatrix`, `autToGL`, and `gnMulEquivAut`
    cover all `1 ≤ n`.
  - In **Corollary 3.9** (`starMul`, `vecOfPair_starMul_eq_sum_le`), the transferred `⋆`-product
    on `Lˣ × L^{n-2}` produces the `(n - 1)`-tuple `(β_1, ..., β_{n-1})` (correcting a minor index
    typo `(β_1, ..., β_n)` in the displayed formula of the preprint).
  - In **Propositions 3.10, 3.11(2), 3.12, and Theorem 3.14**
    (`existsUnique_algEquiv_of_autTruncPoly`, `baseAutOfTruncAut`, `liftFieldAutHom_injective`,
    `autTruncPolyMulEquivSemidirect`, `autTruncPolyMulEquivGnSemidirect`), `1 ≤ n` is stated
    explicitly to exclude the zero ring `L[X]/(X^0)`, on which `Aut_K(L[X]/(X^0))` is trivial.

## Source & Attribution

- **Title**: *One generator algebras* (*One generator algebras over perfect fields* in compiled `.tex`)
- **Author(s)**: Mohamad Maassarani
- **Copyright**: Copyright © 2025 Mohamad Maassarani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20187 (`arXiv:2512.20187`, `arXiv:2512.20187v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Module Map

The umbrella module `Papers/arxiv_2512_20187.lean` (`Papers.arxiv_2512_20187`) exports seven
modules matching the structure of `one_generator_algebras.tex`:

1. **`ProductClassification.lean`** (Section 1):
   - Defines `IsTwoIdempotentRing R` (nontrivial rings whose only idempotents are `0` and `1`),
     unit basis idempotents `unitBasis`, and left-unit rings/algebras `EOne a = {x | a * x = x}`.
   - Proves the subset-sum characterization of idempotents (`isIdempotentElem_pi_iff`), the
     cardinality formula `2 ^ (∑ i, n i)` (`card_idempotents_pi`), the decomposition of `E₁(a)`
     (`EOneUnitBasisRingEquiv`, `EOneUnitBasisAlgEquiv`, `EOneSumUnitBasisFinRingEquiv`,
     `EOneSumUnitBasisFinAlgEquiv`), the minimal-idempotent criterion
     (`exists_addEquiv_mul_EOne_unitBasis_iff`, `exists_linearEquiv_mul_EOne_unitBasis_iff`), and
     uniqueness of factors and exponents (`pi_fin_ringEquiv_eq_length_and_exponents`,
     `pi_fin_algEquiv_eq_length_and_exponents`, `pi_ringEquiv_exists_equiv`,
     `pi_algEquiv_exists_equiv`).

2. **`WreathAutomorphisms.lean`** (Section 2):
   - Proves factor permutation (`ringAut_permutes_EOne`, `algAut_permutes_EOne`), block
     stabilization (`piBlockAutMulEquivRing`, `piBlockAutMulEquivAlg`), injectivity and
     surjectivity of the wreath-product action `Θ : Aut(B) ≀ S_n →* Aut(B^n)`
     (`wreathToRingAutMonoidHom_injective`, `wreathRingAutMulEquiv`, `wreathAlgAutMulEquiv`), and
     the full product-of-wreath-products decomposition (`piRingAutMulEquivWreath`,
     `piAlgAutMulEquivWreath`).

3. **`OneGeneratorStructure.lean`** (Section 3.1, Theorem 3.1–Proposition 3.4):
   - Proves the primary quotient isomorphism `K[X]/(P^n) ≃ₐ[K] (K[X]/(P))[Y]/(Y^n)` for
     irreducible `P` over a perfect field `K` (`adjoinRootPowEquiv`), properties of the monic
     irreducible polynomial count `φ(L)` (`one_le_phi`, `phi_lt_top_iff_finite`), the structure
     theorem classifying nontrivial one-generator `K`-algebras into `K[X]` or finite products
     `OneGenModel L n` (`oneGenAlgebra_structure`, `oneGenModel_equiv_adjoinRoot`,
     `oneGenModel_adjoin_eq_top`), and the idempotent and isomorphism invariants of `L[X]/(X^n)`
     (`isIdempotentElem_adjoinRoot_X_pow_eq_zero_or_one`,
     `nonempty_algEquiv_adjoinRoot_X_pow_iff`).

4. **`IsomorphismClassification.lean`** (Section 3.1, Theorem 3.5):
   - Proves the isomorphism classification of model algebras `OneGenModel L n` up to permutation
     of extension classes and equality of multiplicity tuples (`oneGenModel_iso_iff`,
     `oneGenModel_iso_iff_equiv`).

5. **`TruncatedAutomorphisms.lean`** (Section 3.2.1, Proposition 3.7):
   - Establishes the canonical power basis `(1, X, ..., X^{n-1})` on
     `TruncPoly L n = AdjoinRoot (X^n)` (`truncPowerBasis`) and classifies `Aut_L(L[X]/(X^n))` via
     `(λ_1, ..., λ_{n-1}) ∈ Lˣ × L^{n-2}` for `2 ≤ n` (`aut_root_eq_sum_pos`,
     `existsUnique_aut_root_eq`, `autEquivProd`, and `autTruncPolyOneUnique` for `n = 1`).

6. **`TruncatedMatrixGroup.lean`** (Section 3.2.1, Equation (2), Proposition 3.8, and Corollary 3.9):
   - Defines the composition-sum entries `α_{ij}(λ)` (`alpha`) and lower-triangular matrices
     `A(λ)` (`matrixA`), proves the block-matrix representation `1 ⊕ A(λ)` in the power basis
     (`toMatrix_autTruncPoly_eq_fromBlocks`), constructs the subgroup
     `GnSubgroup L n ≤ GL (Fin (n - 1)) L` and its isomorphism `G_n(L) ≃* Aut_L(L[X]/(X^n))`
     (`gnMulEquivAut`), and transfers the group structure to `Lˣ × L^{n-2}` via the `⋆`-product
     (`starMul`, `StarParam`, `starGroup`, `starParamMulEquivGn`).

7. **`SemidirectAutomorphisms.lean`** (Section 3.2, Theorem 3.6, and Section 3.2.2):
   - Proves the wreath-product decomposition of `Aut_K(OneGenModel L n)`
     (`oneGenModelAutMulEquivWreath`), stabilization of `L ⊂ L[X]/(X^n)` under `Aut_K(L[X]/(X^n))`
     for finite extensions `L / K` over a perfect field (`exists_algEquiv_of_autTruncPoly`,
     `baseAutOfTruncAut`), the injective lift homomorphism `Φ : Aut_K(L) →* Aut_K(L[X]/(X^n))`
     (`liftFieldAut`, `liftFieldAutHom_injective`), the semidirect decompositions
     `Aut_K(L[X]/(X^n)) ≃* Aut_L(L[X]/(X^n)) ⋊_θ Aut_K(L)` (`autTruncPolyMulEquivSemidirect`) and
     `Aut_K(L[X]/(X^n)) ≃* G_n(L) ⋊_β Aut_K(L)` (`autTruncPolyMulEquivGnSemidirect`), and the
     combined wreath-semidirect decomposition (`oneGenModelAutMulEquivWreathGnSemidirect`).
