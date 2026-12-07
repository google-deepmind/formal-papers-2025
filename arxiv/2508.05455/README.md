# Rings as Unions of Proper Ideals (`arXiv:2508.05455v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Malcolm Hoong Wai Chen, *Rings as unions of proper ideals*
(`arXiv:2508.05455v2`), built on `Mathlib`, `TauCeti`, and the shared substructure-covering library
in `PaperLib.RingTheory.NonUnitalSubring` (`Covering`, `CoveringReduction`),
`PaperLib.GroupTheory.Coset.SubgroupCover`, and
`PaperLib.GroupTheory.PGroup.CoveringNumber`. All declarations are inside namespace
`Papers.arxiv_2508_05455` and are verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open
conjectures assumed.

## Formalization Notes

This file records discrepancies identified during the Lean 4 formalization of Malcolm Hoong Wai
Chen, *Rings as unions of proper ideals* (`rings-unions-of-ideals-v2.tex`,
`arXiv:2508.05455v2`).

### 1. Proof of Corollary 1.2 (Section 2, line 146): Unital factor rings

- **Source location**: `arXiv:2508.05455v2`, Section 2, *Proof of Corollary 1.2*, line 146 of
  `rings-unions-of-ideals-v2.tex`.
- **Source statement**: After listing the Lucchini–Maróti subring-covering candidates $V \le
  \mathcal{M}_2(\mathbb{Z}_2)$, $W \le \mathcal{M}_3(\mathbb{Z}_2)$, and $X, Y, Z$, the proof
  states:
  > *"Note that $V$ and $W$ are rings with identity, so if $R$ has a factor ring isomorphic to
  > either of them, then $R$ is also a ring with identity, and thus not ideal coverable."*
- **Note**: Having a unital factor ring $R / I \cong V$ or $R / I \cong W$ does not imply
  that $R$ itself possesses a multiplicative identity, nor does it preclude $R$ from being coverable
  by proper left, right, or two-sided ideals.
- **Verified counterexamples**:
  - `Papers.arxiv_2508_05455.subringV_prod_subringX_counterexample` (`CoveringThree.lean`):
    the associative direct-product ring `subringV × subringX` has a two-sided ideal quotient
    isomorphic to `subringV`, admits no multiplicative identity
    (`not_exists_mulIdentity_prod_subringX`), and satisfies
    `TwoSidedIdeal.coveringNumber = 3`, `leftIdealCoveringNumber = 3`, and
    `rightIdealCoveringNumber = 3` (via its projection onto `subringX`).
  - `Papers.arxiv_2508_05455.subringW_prod_subringX_counterexample` (`CoveringThree.lean`):
    analogously, `subringW × subringX` admits a two-sided ideal quotient isomorphic to `subringW`,
    has no multiplicative identity, and satisfies `TwoSidedIdeal.coveringNumber = 3`,
    `leftIdealCoveringNumber = 3`, and `rightIdealCoveringNumber = 3`.
- **Status of Corollary 1.2 and proof repair**: Corollary 1.2 itself holds unconditionally as
  stated for every associative non-unital ring `[NonUnitalRing R]`. Rather than passing through
  factor rings isomorphic to $V$ or $W$, `CoveringThree.lean` proves all three equivalences of
  Corollary 1.2 (`twoSidedIdealCoveringNumber_eq_three_iff`, `leftIdealCoveringNumber_eq_three_iff`,
  `rightIdealCoveringNumber_eq_three_iff`, and `idealCoveringNumbers_eq_three_characterization`)
  directly from Scorza's decomposition of three-subgroup covers.

## Source & Attribution

- **Title**: *Rings as unions of proper ideals*
- **Author(s)**: Malcolm Hoong Wai Chen
- **Copyright**: Copyright © 2025 Malcolm Hoong Wai Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05455 (`arXiv:2508.05455v2`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Module Map

Root entry point: [`Papers/arxiv-2508.05455.lean`](Papers/arxiv_2508_05455/).

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2508_05455/Defs.lean) | §1 (Cor. 1.2 defs), §2 (presentations, $R_4$ quotients, $X, Y, Z$) | `RingR1`–`RingR4`, `ringR1Lift`–`ringR4Lift`, `idealJl`, `idealJr`, `quotientIdealJlEquivR2`, `quotientIdealJrEquivR3`, `subringX`, `subringY`, `subringZ`, `subringXEquivR1`–`subringZEquivR3` |
| [`Families.lean`](Papers/arxiv_2508_05455/Families.lean) | §1 (Eq. 1.1, Thm. 1.1), §2 (Lem. 2.1, proof of Thm. 1.1) | `coveringNumber_chain_inequalities`, `orderPSquareSubgroup`, `isLeftIdealCoverable_iff_orderPSquareSubgroup`, `idealCoveringNumbers_ringFamilies`, `exists_rings_idealCoveringNumbers`, `coveringNumbers_subringX`–`Z` |
| [`CoveringThree.lean`](Papers/arxiv_2508_05455/CoveringThree.lean) | §1 (Cor. 1.2), §2 (proof of Cor. 1.2, $V$, $W$) | `twoSidedIdealCoveringNumber_eq_three_iff`, `leftIdealCoveringNumber_eq_three_iff`, `rightIdealCoveringNumber_eq_three_iff`, `subringV`, `subringW`, `subringV_prod_subringX_counterexample`, `subringW_prod_subringX_counterexample` |
| [`PrimePowerReduction.lean`](Papers/arxiv_2508_05455/PrimePowerReduction.lean) | §1 (Rem. 1.3), §3 (orders $< 16$) | `remark_finite_quotient_reduction`, `finiteRing_is*Coverable_iff_exists_primaryComponent`, `remark_prime_power_reduction`, `addSubgroup_isCoverable_iff_of_card_eq_prime_pow`, `remark_prime_power_sharp_bound`, `prime_pow_ge_two_lt_sixteen`, `coveringNumbers_eq_top_of_squarefree_natCard` |
| [`SmallOrder.lean`](Papers/arxiv_2508_05455/SmallOrder.lean) | §3 (Tables 1 & 2) | `ringEquiv_order4_of_isCoverable`, `ringEquiv_odd_prime_sq_of_isCoverable`, `ringEquiv_order9_of_isCoverable`, `table1_order4_profiles`, `table1_order9_profiles`, `coveringNumber_zmod3_prod_zmod3`, `table2_order8_profiles` |
| [`MatrixFiniteField.lean`](Papers/arxiv_2508_05455/MatrixFiniteField.lean) | §3 (Werner matrix rings, Questions 2 & 3) | `topRowMatrixSubring`, `leftColMatrixSubring`, `werner_galoisField_matrix_rings`, `question3_prime_two_characterization`, `strict_inequalities_covering_chain` |

## Scope & Formalization Notes

- **Axiom scope**: All results are proved in pure Lean under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Unconditional proof of Corollary 1.2**: `CoveringThree.lean` proves all three equivalences of
  Corollary 1.2 directly for arbitrary `[NonUnitalRing R]` from Scorza's theorem in
  `PaperLib.GroupTheory.Coset.SubgroupCover`, without invoking Lucchini–Maróti's
  classification or the unital-factor proof step discussed in [Formalization Notes](#formalization-notes).
- **Small-order tables (Tables 1 & 2)**: `SmallOrder.lean` classifies all subring-coverable
  associative rings of order $4$ and odd prime-square order $p^2$ (including order $9$) up to
  `RingEquiv`, verifies their exact covering-number profiles (`table1_order4_profiles`,
  `table1_order9_profiles`, `coveringNumber_zmod3_prod_zmod3`), and constructs explicit order-$8$
  associative rings realizing all five rows of Table 2 (`table2_order8_profiles`, including
  `subringW` and `RingR4 2`). Index numbers `(n, j)` in GAP's `SmallRing` database are library
  catalog identifiers and are cross-referenced rather than imported from GAP.
- **Section 3 matrix rings & open questions**: Section 3 notes a private communication from
  Nicholas Werner describing $3 \times 3$ matrix rings over $\mathbb{F}_q$; `MatrixFiniteField.lean`
  formalizes the explicit $3 \times 3$ matrix subrings `topRowMatrixSubring (GaloisField p d)` and
  `leftColMatrixSubring (GaloisField p d)`, proving $\eta_\ell = q + 1$ (resp. $\eta_r = q + 1$)
  and $\eta = \top$. Section 3's three concluding questions remain open in general; resolved
  special cases proved here include the $p = 2$ characterization (`question3_prime_two_characterization`)
  and concrete witnesses for strict inequalities throughout Eq. (1.1)
  (`strict_inequalities_covering_chain`).
