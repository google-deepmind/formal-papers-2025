# Decidability and Characterization of Expansivity for Group Cellular Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Niccolo' Castronuovo, Alberto Dennunzio, and Luciano Margara,
*"Decidability and Characterization of Expansivity for Group Cellular Automata"* (`arXiv:2510.14568`).

Every compiled definition, lemma, theorem, corollary, remark/observation, algorithm, and example in
`main.tex` is formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero megatheorem axioms, and
genuinely computable decision procedures (`decideInjective`, `decideExpansive`,
`decideExpansiveAbelian`, `decideExpansiveSimpleProd`, and their `Decidable` instances).

## Source & Attribution

- **Title**: *Decidability and Characterization of Expansivity for Group Cellular Automata*
- **Author(s)**: Niccolo' Castronuovo, Alberto Dennunzio, Luciano Margara
- **Copyright**: Copyright © 2025 Niccolo' Castronuovo, Alberto Dennunzio, Luciano Margara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14568 (`arXiv:2510.14568v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external background results cited in the paper's proofs—including Curtis–Hedlund–Lyndon for
GCAs, the 1D Garden of Eden theorem, Kitchens' descending chain condition and the Glöckner–Raja
extension reduction for expansivity, the structure of finite invariantly simple groups, the
coordinate-permutation-shift-automorphism representation on products of non-abelian simple groups,
and the algebraic characterization and mixing criterion for linear cellular automata over
`(ℤ/pℤ)^n`—are proved directly in Lean 4 under standard Lean axioms.

## Main Results & Source Mapping

All public declarations live in `namespace Papers.arxiv_2510_14568` across the modules in
`Papers/arxiv_2510_14568/`. Note that Appendix A of `main.tex`
(lines 1203–1389) is enclosed in `\begin{comment}...\end{comment}` and is not part of the compiled
document; the main body contains 17 core statements (5 definitions, 3 lemmas, 7 theorems,
1 corollary, 1 algorithm) plus 2 remarks/observations and 1 example, all formalized below.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`def:expansivity`, L414–422) | `GCA.IsExpansive`, `GCA.IsPositivelyExpansive` | `Defs.lean` |
| Definition 2 (`def:transitivity`, L424–426) | `GCA.IsTopologicallyTransitive`, `GCA.IsTopologicallyMixing` | `Defs.lean` |
| Curtis–Hedlund–Lyndon & local rules (L402–404, L506–511) | `LocalGCA`, `GCA.exists_localGCA`, `LocalGCA.compHom`, `LocalGCA.localRule_eq_prod_compHom` | `Defs.lean` |
| 1D Garden of Eden & reversible GCAs (L408–412, L1109) | `GCA.surjective_of_injective`, `GCA.bijective_of_injective`, `GCA.surjective_of_isPositivelyExpansive`, `GCA.invOfInjective`, `GCA.zpow` | `GardenOfEden.lean` |
| Invariantly simple group structure (L496) | `IsFullyInvariant`, `IsInvariantlySimple`, `invariantlySimple_equiv_pi_simple`, `invariantlySimple_commGroup_equiv_zmod_pi` | `Defs.lean`, `InvariantlySimple.lean` |
| Remark 1 (`exp_vs_front`, L555–568) | `GCA.isExpansive_iff_front`, `GCA.isPositivelyExpansive_iff_front` | `Fronts.lean` |
| Lemma 1 (`lyapunov`, L587–630) | `GCA.isExpansive_iff_exists_uniform_front_bound` | `Fronts.lean` |
| Definition 3 (`angular`, L635–643) | `IsLowerAngular`, `IsUpperAngular` | `Fronts.lean` |
| Lemma 2 (`l1`, L782–804) | `GCA.upperAngular_step`, `GCA.lowerAngular_step` | `Fronts.lean` |
| Lemma 3 (`noangular`, L814–836) | `GCA.not_isLowerAngular_of_pos_gt` | `Fronts.lean` |
| Theorem 1 (`su_p`, L842–911) | `GCA.subInv`, `GCA.isExpansive_iff_subInv_isPositivelyExpansive_zmod_pi`, `GCA.isExpansive_iff_subInv_isPositivelyExpansive_of_exponent_prime` | `Abelian.lean` |
| Theorem 2 (`su_ab`, L916–925) | `GCA.isExpansive_iff_subInv_isPositivelyExpansive` | `Abelian.lean` |
| Corollary 1 (L926–935) | `decideExpansiveAbelian`, `decideExpansiveAbelian_eq_true_iff`, `decidableIsExpansiveAbelian`, `isPositivelyExpansive_evalMatrix_iff`, `isExpansive_evalMatrix_iff` | `Decidability.lean`, `LinearCAChar.lean`, `CompLaurent.lean` |
| Definition 4 (`tilde_barra_def`, L956–969) | `GCA.PreservesSubgroup`, `GCA.restrict`, `GCA.quotient`, `LocalGCA.restrict`, `LocalGCA.quotient`, `LocalGCA.preservesSubgroup_iff_compHom` | `Defs.lean` |
| Theorem 3 (`expansive`, L995–1007) | `GCA.isExpansive_iff_restrict_and_quotient`, `GCA.injective_iff_restrict_and_quotient` | `GroupSubshift.lean`, `GardenOfEden.lean` |
| Algorithm 1 (`Decomposition`, L1017–1032) | `CosetGroup`, `LocalGCA.quotientCoset`, `GCAComponent`, `decomposition` | `Decomposition.lean` |
| Theorem 4 (`rem`, L1043–1054) | `decomposition_invariantlySimple`, `decomposition_injective_iff`, `decomposition_isExpansive_iff` | `Decomposition.lean` |
| Definition 5 (L1056–1062) | `GCA.IsMinimalWrt`, `isMinimalWrt_iff_single_cycle` | `SimpleProducts.lean` |
| Theorem 5 (`simpleiso`, L1067–1092) & Eq. `(Delta)` (L1085) | `simpleProd_gca_structure`, `exists_pow_eq_pure_shift`, `simpleProd_expansive_mixing_transitive_iff`, `isTopologicallyTransitive_iff_isExpansive_of_nonabelian_simple_prod`, `decideExpansiveSimpleProd`, `decideExpansiveSimpleProd_eq_true_iff`, `decidableIsExpansiveSimpleProd`, `decidableIsTopologicallyTransitiveSimpleProd` | `SimpleProducts.lean`, `Decidability.lean` |
| Theorem 6 (`espimplicatrans`, L1096–1116) | `GCA.isTopologicallyTransitive_of_isExpansive` | `Decomposition.lean` |
| Observation / Remark 2 (L1120–1122) | `GCA.isTopologicallyMixing_of_isExpansive` | `Decomposition.lean` |
| Example 1 (`ex:1`, L1124–1153) | `example1Matrix`, `example1GCA`, `example1GCA_injective`, `example1GCA_isTopologicallyMixing`, `example1GCA_isTopologicallyTransitive`, `example1GCA_not_isExpansive`, `exists_injective_transitive_not_expansive` | `LinearCAMixing.lean` |
| Theorem 7 (`main2`, L1156–1167) | `decideInjective`, `decideInjective_eq_true_iff`, `decidableInjective`, `decideExpansive`, `decideExpansive_eq_true_iff`, `decidableIsExpansive` | `Decidability.lean` |

### Non-Degenerate Witnesses

In addition to `exists_injective_transitive_not_expansive` (Example 1 on `(ℤ/2ℤ)^2`),
`Decidability.lean` provides unconditional non-degenerate witnesses covering all group classes:

- `witness_alternating5_simple_nonabelian`: `alternatingGroup (Fin 5)` is finite, simple, and
  non-abelian, and the left shift on `Fin 2 → alternatingGroup (Fin 5)` is expansive and
  topologically mixing.
- `witness_perm3_not_invariantlySimple`: `Equiv.Perm (Fin 3)` is non-abelian and not invariantly
  simple (`A_3` is a proper nontrivial fully invariant subgroup), and its left shift is expansive
  and topologically mixing.
- `witness_decideExpansive_zmod2`: `decideExpansive` evaluates to `true` on the left shift over
  `(ℤ/2ℤ)^2`.

## Module Structure

- `Papers/arxiv_2510_14568/Defs.lean`: shift, Tychonoff distance, `GCA`, `LocalGCA`,
  Curtis–Hedlund–Lyndon, Definitions 1, 2, and 4, fully invariant subgroups, invariantly simple
  groups.
- `Papers/arxiv_2510_14568/GardenOfEden.lean`: 1D Garden of Eden theorem, reversible GCA iterates
  (`zpow`), subgroup/quotient injectivity equivalence.
- `Papers/arxiv_2510_14568/Fronts.lean`: left/right fronts, spatial reflection, Remark 1, Lemma 1,
  Definition 3, Lemma 2, Lemma 3.
- `Papers/arxiv_2510_14568/GroupSubshift.lean`: Kitchens descending chain condition for two-sided
  and one-sided group subshifts, Theorem 3 (`GCA.isExpansive_iff_restrict_and_quotient`), positive
  expansivity and mixing lifting across extensions.
- `Papers/arxiv_2510_14568/Abelian.lean`: difference GCA `F - F⁻¹` (`GCA.subInv`), Frobenius
  identities, Theorem 1 (`su_p`), and Theorem 2 (`su_ab`).
- `Papers/arxiv_2510_14568/LinearCA.lean`: Laurent polynomial matrix representation of GCAs over
  `(ℤ/pℤ)^n`, order/degree bounds (`ordX`, `degX`, `HasStrictMinOrder`, `HasStrictMaxDeg`).
- `Papers/arxiv_2510_14568/LinearCAChar.lean`: formal power-series Weierstrass/Hensel
  factorization and exact algebraic characterization of positive expansivity and expansivity over
  `(ℤ/pℤ)^n`.
- `Papers/arxiv_2510_14568/LinearCAMixing.lean`: topological mixing of expansive linear GCAs over
  `(ℤ/pℤ)^n` and Example 1 (`ex:1`).
- `Papers/arxiv_2510_14568/InvariantlySimple.lean`: classification of nontrivial finite
  invariantly simple groups as direct powers of finite simple groups.
- `Papers/arxiv_2510_14568/SimpleProducts.lean`: structure theorem for injective GCAs on products
  of isomorphic finite non-abelian simple groups, Definition 5, Equation `(Delta)`, and Theorem 5.
- `Papers/arxiv_2510_14568/Decomposition.lean`: computable `CosetGroup` and
  `LocalGCA.quotientCoset`, Algorithm 1 (`decomposition`), Theorem 4 (`rem`), Theorem 6
  (`espimplicatrans`), and Observation / Remark 2.
- `Papers/arxiv_2510_14568/CompLaurent.lean`: computable sparse Laurent polynomials (`CompLaurent`),
  computable characteristic polynomial and order/degree tests, and computable abelian invariantly
  simple decision procedures.
- `Papers/arxiv_2510_14568/Decidability.lean`: computable non-abelian invariantly simple decision
  procedure, Theorem 5 decidability, Theorem 7 (`main2`), Corollary 1, and non-vacuity witnesses.

## Upstream Libraries Reused

- **TauCeti**: `TauCeti.Dynamics.Symbolic.FullShift` (`SymbolicDynamics.FullShift.shift`) and
  `TauCeti.Algebra.Polynomial.Laurent.Coeff`.
- **Mathlib**: finite and simple groups (`Subgroup`, `QuotientGroup`, `IsSimpleGroup`,
  `alternatingGroup`, `MulAut`, `orderOf`), Laurent polynomials and formal Laurent/power series
  (`LaurentPolynomial`, `LaurentSeries`, `PowerSeries`, `Matrix.charpoly`, `ZMod`), and
  product/discrete topology (`DiscreteTopology`, `CompactSpace`).
