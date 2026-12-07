# Semigroup Congruences and Subsemigroups of the Direct Square

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Callum Barber and Nik Ruškuc, *Semigroup Congruences and Subsemigroups of
the Direct Square* (`arXiv:2504.02428`, *Bull. Aust. Math. Soc.* 113 (2026), 123–134).

## Scope & Verification

Every compiled definition, example, proposition, theorem, claim, and corollary of the paper is
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with two missing hypotheses in Section 4 repaired and documented alongside compiling
counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2504.02428.lean`](Papers/arxiv_2504_02428/) — Root module re-exporting all six
  submodules.
- [`Defs.lean`](Papers/arxiv_2504_02428/Defs.lean) — Section 1 (Definitions 1.1 & 1.4, Proposition 1.2, Mal'cev-term
  generalization, Examples 1.3 & 1.5, canonical group-semigroup predicate `IsGroupSemigroup`) and
  Theorem 2.1 (`IsDSC.isSimple`).
- [`CompletelySimple.lean`](Papers/arxiv_2504_02428/CompletelySimple.lean) — Section 2 (Suschkewitsch's Theorem,
  Theorem 2.2 on completely simple DSC semigroups, Corollaries 2.3–2.5 on stable, periodic, and
  finite semigroups, Theorems 2.6–2.7 on inverse semigroups and diagonal inverse subsemigroups) and
  the Section 3 Rees matrix DSC reduction (`reesMatrix_isSimple_iff`,
  `reesMatrix_base_isDSC_of_isDSC`).
- [`InfiniteNonDSC.lean`](Papers/arxiv_2504_02428/InfiniteNonDSC.lean) — Section 3 (Theorem 3.1 on quotients and
  homomorphic images of DSC semigroups, Bruck–Reilly extensions and Theorem 3.2, generalized
  Baer–Levi semigroups and Theorem 3.3).
- [`ByleenMonoid.lean`](Papers/arxiv_2504_02428/ByleenMonoid.lean) — Section 4 Part 1 (monoid actions, Definition 4.1 for
  $\mathcal{C}^1(S; \alpha, \beta; P)$, Byleen's unique normal form equivalence `byleenNFEquiv`
  under matrix-action compatibility, Definition 4.2 for 2-transitive matrices, and Claims 1–6 of
  Theorem 4.3).
- [`NonGroupDSC.lean`](Papers/arxiv_2504_02428/NonGroupDSC.lean) — Section 4 Part 2 (2-transitivity cardinality
  consequences, Theorem 4.3 `byleen_diagonalSubsemigroup_eq_or_top` /
  `byleen_diagonalSubsemigroups_eq_pair`, Byleen's bisimplicity theorem, regularity, non-group and
  non-DSC subsemigroup lemmas, explicit countable compatible 2-transitive construction, and
  Corollary 4.4(i)–(iii)).
- [`Errata.lean`](Papers/arxiv_2504_02428/Errata.lean) — Compiling counterexamples under standard Lean axioms for the two
  Section 4 formalization notes in `## Formalization Notes`.

## Formalization Notes

The notes below record two hypotheses needed for the literal statements in Section 4 of Callum Barber
and Nik Ruškuc, *Semigroup Congruences and Subsemigroups of the Direct Square* (`arXiv:2504.02428`,
`Reflexive5.tex`). Each item is paired with a counterexample proved
under standard Lean axioms in `Papers/arxiv-2504.02428/Errata.lean` and an adjusted formulation proved in
`Papers/arxiv-2504.02428/ByleenMonoid.lean` and `Papers/arxiv-2504.02428/NonGroupDSC.lean`.

### 1. Matrix-action compatibility in Definition 4.1, unique normal form, and Theorem 4.3

- **Source location**: `Reflexive5.tex:505–518`, `Reflexive5.tex:538–540` (Theorem 4.3),
  `arXiv:2504.02428`.
- **Note**: Definition 4.1 defines $\mathcal{C}^1(S; \alpha, \beta; P)$ by the monoid
  presentation
  $$\langle W \mid ab = p_{a, b},\; as = a \triangleright s,\; sb = s \triangleleft b,\;
  st = s \cdot t,\; 1 = \epsilon \rangle$$
  for an arbitrary $A \times B$ matrix $P = (p_{a, b})$ over $W = A \cup B \cup S$, without
  requiring the compatibility condition $p_{a \triangleright s, b} = p_{a, s \triangleleft b}$ for
  all $a \in A$, $s \in S$, $b \in B$. Without this condition, the associative overlap
  $(a s) b = a (s b)$ forces $p_{a \triangleright s, b} = p_{a, s \triangleleft b}$ in
  $\mathcal{C}^1(S; \alpha, \beta; P)$. When $P$ is 2-transitive and even a single entry pair
  disagrees ($p_{a \triangleright s, b} \neq p_{a, s \triangleleft b}$), Claim 3 collapses every
  generator in $W$ to $1$, so $\mathcal{C}^1(S; \alpha, \beta; P)$ is the trivial one-element
  monoid. In particular, unique normal form $v s u$ (line 518) fails, and Theorem 4.3's conclusion
  that $\mathcal{C}^1(S; \alpha, \beta; P)$ has two diagonal subsemigroups fails (it has only one,
  since $\Delta = T \times T$).
- **Counterexample**: `Papers.arxiv_2504_02428.erratum_incompatible_byleen_subsingleton`
  constructs faithful actions of $\mathbb{Z}^\times \cong C_2$ on $A = B = \mathbb{N}$ and a
  2-transitive matrix `erratumIncompatibleP` satisfying $p_{0 \triangleright (-1), 0} = a_0 \neq
  a_1 = p_{0, (-1) \triangleleft 0}$, and proves that the resulting $\mathcal{C}^1$ is a
  subsingleton with $\Delta = \top$.
- **Formalization**: Adding the compatibility hypothesis `IsCompatibleByleenMatrix α β P`
  ($\forall a \in A, s \in S, b \in B,\; p_{a \triangleright s, b} = p_{a, s \triangleleft b}$)
  restores Byleen's unique normal form theorem (`byleenNFEquiv`), Theorem 4.3
  (`byleen_diagonalSubsemigroups_eq_pair`), and Corollary 4.4(i)–(iii). The amended hypotheses are
  jointly inhabited for every countable monoid $S$ via `regRightAction`, `regLeftAction`, and
  `countableCompatibleTwoTransitiveP` (and explicitly instantiated on the nontrivial group
  $\mathbb{Z}^\times$ in `theorem43_nonvacuity_unitsInt`).

### 2. Non-singleton alphabet assumption in Definition 4.2, line 532, and Theorem 4.3

- **Source location**: `Reflexive5.tex:523–540` (Definition 4.2, remark on line 532, and
  Theorem 4.3), `arXiv:2504.02428`.
- **Note**: Definition 4.2 requires only that $A$, $B$, and $C$ be non-empty sets before
  quantifying over distinct pairs $a_1 \neq a_2 \in A$ and $b_1 \neq b_2 \in B$. When
  $|A| = |B| = 1$, both universal clauses hold vacuously, so the remark on line 532 (that $A$ and
  $B$ must be infinite) and Theorem 4.3 fail: for $|A| = |B| = |S| = 1$ and $p_{a, b} = 1$, the
  presented monoid $\mathcal{C}^1(S; \alpha, \beta; P)$ is isomorphic to the bicyclic monoid, which
  is not DSC.
- **Counterexample**: `Papers.arxiv_2504_02428.erratum_singleton_byleen_not_isDSC` exhibits
  $A = B = S = \mathrm{Unit}$ with $p_{(), ()} = 1$, verifies all literal hypotheses of Definitions
  4.1–4.2 and matrix compatibility, establishes $\mathcal{C}^1 \cong B$, and proves `¬ IsDSC`.
- **Formalization**: Adding `[Nontrivial A]` (or equivalently `[Nontrivial B]`, as each implies the other
  and forces both $A$ and $B$ to be infinite: `IsTwoTransitiveMatrix.nontrivial_right_of_left`,
  `IsTwoTransitiveMatrix.infinite_left`, `IsTwoTransitiveMatrix.infinite_right`) restores line 532
  and Theorem 4.3 (`byleen_diagonalSubsemigroup_eq_or_top`,
  `byleen_diagonalSubsemigroups_eq_pair`).

## Source & Attribution

- **Title**: *Semigroup Congruences and Subsemigroups of the Direct Square*
- **Author(s)**: Callum Barber, Nik Ruškuc
- **Copyright**: Copyright © 2025 Callum Barber, Nik Ruškuc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02428v1 (`arXiv:2504.02428v1`); DOI:
  https://doi.org/10.1017/S0004972725100166; *Bull. Aust. Math. Soc.* 113 (2026), 123–134
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.
