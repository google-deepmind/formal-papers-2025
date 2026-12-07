# New Results On $S$-$r$-ideals in Commutative Rings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *New Results On $S$-$r$-ideals in Commutative Rings*
(`arXiv:2505.19198`, staged revision dated `2025-09-15`) by Abuzer Gündüz, Osama A. Naji, and
Mehmet Özen. All definitions, examples, lemmas, propositions, theorems, remarks, and corollaries in
Sections 1–4 of the paper are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_19198`.

## Formalization Notes

The notes below record three minor disjointness and proper-ideal hypothesis omissions noted while
formalizing Abuzer Gündüz, Osama A. Naji, and Mehmet Özen, *New Results On $S$-$r$-ideals in
Commutative Rings* (`arXiv:2505.19198`, staged revision `2025-09-15`,
`New_Results_On__S-r-_ideals_in_Commutative_Rings.tex`). In each case, the natural condition
intended by the authors' proof is made explicit in the repaired Lean statement, and a self-contained
counterexample on $\mathbb{Z}/6\mathbb{Z}$ satisfying all standing assumptions of the paper is
verified in Lean.

### 1. Proposition 2.3 (Section 2, lines 183–189)

- **Compiled statement (`arXiv:2505.19198`, lines 183–185)**:
  *"If $A \subseteq zd(H)$ is not an $S$-$r$-ideal, then there are two ideals $B$ and $K$ such that
  $B \cap reg(H) \neq \varnothing$, $A \subset_{\neq} B, K$ and $BK \subseteq A$."*
- **Note**:
  Definition 2.1 introduces $S$-$r$-ideals for ideals $A$ satisfying $A \cap S = \varnothing$, and
  the proof on line 188 negates the witness condition directly as `"Assume that \forall s \in S,
  \exists r, x \in H, rx \in A with Ann(r) = 0 and sx \notin A"`, tacitly assuming $A \cap S =
  \varnothing$. If $A \cap S \neq \varnothing$, then $A$ is not an $S$-$r$-ideal, yet the
  factorization conclusion need not hold: in the reduced commutative ring $H =
  \mathbb{Z}/6\mathbb{Z}$ with multiplicatively closed subset $S = \{1, 4\}$ ($0 \notin S$) and
  nonzero proper ideal $A = 2\mathbb{Z}/6\mathbb{Z} = \{0, 2, 4\} \subseteq \mathrm{zd}(H)$, we
  have $4 \in A \cap S$ (so $A$ is not an $S$-$r$-ideal), while $A$ is maximal so any ideals $B, K$
  strictly containing $A$ satisfy $B = K = H$ and $BK = H \nsubseteq A$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2505_19198.not_exists_lt_mul_le_zmodSixIdempSubmonoid`
    ([`Defs.lean`](Papers/arxiv_2505_19198/Defs.lean))
  - Amended statement (adding `Disjoint (A : Set H) S`):
    `Papers.arxiv_2505_19198.exists_isRegularIdeal_and_lt_mul_le_of_not_isSRIdeal`
    ([`Defs.lean`](Papers/arxiv_2505_19198/Defs.lean))

### 2. Proposition 2.9 (Section 2, lines 334–342)

- **Compiled statement (`arXiv:2505.19198`, lines 334–336)**:
  *"Take $H$ to be a ring such that every ideal $A$ of $H$ is an annihilator ideal (i.e. for every
  ideal of $A$ there exists $T \subseteq R$ such that $A = Ann(T)$) with $Ann(T) \cap S =
  \varnothing$ then every ideal of $H$ is an $S$-$r$-ideal. Moreover, for any two ideals $A$ and
  $B$ in the ring $H$, there exists an ideal $K$ such that $Ann(A) + Ann(B) = Ann(K)$, in this case
  $Ann(A) + Ann(B)$ is an $S$-$r$-ideal."*
- **Note**:
  Under the hypothesis that every ideal of $H$ is an annihilator ideal, every ideal $A$ disjoint
  from $S$ is an $S$-$r$-ideal (`isSRIdeal_of_forall_exists_eq_colon_bot`), and for any two ideals
  $A, B$ of $H$ there unconditionally exists an ideal $K$ with $\mathrm{Ann}(A) + \mathrm{Ann}(B) =
  \mathrm{Ann}(K)$ (`exists_annihilator_sup_eq_annihilator`). However, the concluding assertion that
  $\mathrm{Ann}(A) + \mathrm{Ann}(B)$ is an $S$-$r$-ideal invokes Proposition 2.8 (`\ref{Ann(S)}`),
  which requires $(\mathrm{Ann}(A) + \mathrm{Ann}(B)) \cap S = \varnothing$. In $H =
  \mathbb{Z}/6\mathbb{Z}$ (where every ideal is a point annihilator) with $S = \{1\}$ ($0 \notin S$)
  and proper nonzero ideals $A = 2\mathbb{Z}/6\mathbb{Z}$ and $B = 3\mathbb{Z}/6\mathbb{Z}$ (both
  disjoint from $S$), one has $\mathrm{Ann}(A) + \mathrm{Ann}(B) = 3\mathbb{Z}/6\mathbb{Z} +
  2\mathbb{Z}/6\mathbb{Z} = H = \mathrm{Ann}(0)$, which meets $S$ at $1$ and is therefore not an
  $S$-$r$-ideal.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2505_19198.not_isSRIdeal_annihilator_sup_zmod_six`
    ([`Characterizations.lean`](Papers/arxiv_2505_19198/Characterizations.lean))
  - Amended statement (adding `Disjoint ((A.annihilator ⊔ B.annihilator : Ideal H) : Set H) S`):
    `Papers.arxiv_2505_19198.isSRIdeal_annihilator_sup_of_disjoint`
    ([`Characterizations.lean`](Papers/arxiv_2505_19198/Characterizations.lean))

### 3. Corollary 4.1 (Section 4, lines 572–580)

- **Compiled statement (`arXiv:2505.19198`, lines 572–576)**:
  *"Let $S \subseteq reg(H)$ be a finite m.c.s. of $H$. Assume that $H$ is an $S$-$uz$-ring and
  $A \cap S = \emptyset$ for every ideal $A$ of $H$. The followings are equivalent: (1) $H$
  satisfies Property A. (2) $A[x]$ is an $S$-$r$-ideal in $H[x]$, for every ideal $A$ of $H$."*
- **Note**:
  Since $1 \in S$, the unit ideal $A = H$ satisfies $1 \in H \cap S$ in every commutative ring, so
  quantifying over all ideals $A$ of $H$ (rather than all proper ideals $A \neq H$) leaves the
  hypothesis `"A \cap S = \emptyset for every ideal A of H"` uninhabited; likewise in condition (2),
  taking $A = H$ gives $A[X] = H[X]$, which meets $C(S)$ at $1$ and is never an $S$-$r$-ideal. In
  particular, on $H = \mathbb{Z}/6\mathbb{Z}$ with $S = (\mathbb{Z}/6\mathbb{Z})^\times = \{1, 5\}
  \subseteq \mathrm{reg}(H)$, $H$ is an $S$-$uz$-ring satisfying Property A and every proper ideal
  $A \neq H$ satisfies $A \cap S = \varnothing$, yet $H[X]$ is not an $S$-$r$-ideal. Restricting
  both quantifiers over $A$ to proper ideals $A \neq H$ makes the hypotheses jointly satisfiable and
  yields the intended equivalence via Theorem 4.1 and Proposition 2.13.
- **Lean declarations**:
  - Counterexamples: `Papers.arxiv_2505_19198.not_forall_ideal_disjoint_submonoid` and
    `Papers.arxiv_2505_19198.isSUZRing_and_not_isSRIdeal_map_C_top_zmod_six`
    ([`Polynomials.lean`](Papers/arxiv_2505_19198/Polynomials.lean))
  - Amended statement (restricting both quantifiers to `A ≠ ⊤`):
    `Papers.arxiv_2505_19198.hasPropertyA_iff_forall_ne_top_isSRIdeal_map_C`
    ([`Polynomials.lean`](Papers/arxiv_2505_19198/Polynomials.lean))

## Source & Attribution

- **Title**: *New Results On $S-r-$ideals in Commutative Rings*
- **Author(s)**: Abuzer Gündüz, Osama A. Naji, Mehmet Özen
- **Copyright**: Copyright © 2025 Abuzer Gündüz, Osama A. Naji, Mehmet Özen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19198 (`arXiv:2505.19198v2`, staged revision `2025-09-15`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Axiomatic foundation**: Every declaration in `Papers.arxiv_2505_19198` is proved in Lean with
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic
  assumptions or open conjectures.
- **Canonical algebraic carriers**: Commutative rings, ideals, multiplicatively closed subsets,
  regular elements, localizations, minimal primes, Jacobson radicals, amalgamated algebras
  $H_1 \bowtie^f J$, Nagata trivial square-zero extensions $H \propto M$, polynomial rings $H[X]$,
  and polynomial content ideals $c(f)$ are modeled directly on `CommRing`, `Ideal`, `Submonoid`,
  `nonZeroDivisors`, `Localization`, `Ideal.minimalPrimes`, `Ring.jacobson`,
  `RingHom.amalgamatedSubring`, `TrivSqZeroExt`, `Polynomial`, and `Polynomial.contentIdeal`.
- **Routine formalization conventions**: Standard standing conventions in the literature on
  $r$-ideals and $S$-$r$-ideals are made explicit where needed: properness $A \neq H$ in
  Mohamadian's definition of an $r$-ideal (`IsRIdeal`, matching $S = \{1\}$ in `IsSRIdeal`),
  nontriviality `[Nontrivial H]` in the Jacobson-radical maximal-ideal characterization, $(0: H)
  \notin S$ for the zero ideal, nonemptiness of finite subsets in the finite annihilator condition,
  and $a \neq 0$ in the union of point annihilators $\bigcup_{a \neq 0} \mathrm{Ann}_H(a) \subseteq
  \mathrm{Ann}_H(M)$ for trivial extensions (which strictly generalizes the literal union over all
  $a \in H$ so nontrivial modules $M$ are inhabited).
- **Statement discrepancies**: Three minor disjointness / proper-ideal omissions in Proposition
  2.3, Proposition 2.9, and Corollary 4.1 are documented in `## Formalization Notes` alongside
  compiling counterexamples on $\mathbb{Z}/6\mathbb{Z}$ and sharp amended theorems.

## Section-to-Module Mapping

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Section 1 & Section 2 (first part: Def. 2.1 – Prop. 2.4) | [`Papers/arxiv_2505_19198/Defs.lean`](Papers/arxiv_2505_19198/Defs.lean) | Core definitions (`zeroDivisorSet`, `IsRegularIdeal`, `IsSPrimeIdeal`, `IsZZeroIdeal`, `IsRIdeal`, `IsPRIdeal`, `IsSRIdeal`, `IsSZZeroIdeal`, `IsSIdempotent`, `IsSUnit`, `IsUZRing`, `IsSUZRing`, `HasPropertyA`, `HasAnnihilatorCondition`, `HasFiniteAnnihilatorCondition`), separation examples in $\mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}$, $\mathbb{Z} \times \mathbb{Z}$, and $\mathbb{Z}/12\mathbb{Z}$, submonoid transfer, localization characterization, zero-divisor factorization witness, four-way characterization of $\mathrm{reg}(H)$-$r$-ideals, and colon-power stabilization. |
| Section 2 (second part: Prop. 2.5 – Ex. 2.3) | [`Papers/arxiv_2505_19198/Characterizations.lean`](Papers/arxiv_2505_19198/Characterizations.lean) | Implication from $S$-$z^0$-ideals to $S$-$r$-ideals, minimal-prime inheritance, prime zero-divisor characterization, Jacobson-radical maximal-ideal criterion, zero/colon/annihilator constructions, sums of annihilators, minimal-prime plus idempotent annihilator ideals, $S$-idempotent span ideals, characterizations of $S$-$uz$-rings, and the finite-field polynomial example $F[X]$. |
| Section 3 (Lem. 3.1 – Prop. 3.2) | [`Papers/arxiv_2505_19198/SpecialRings.lean`](Papers/arxiv_2505_19198/SpecialRings.lean) | Isomorphism preservation of point annihilators and $S$-$r$-ideals, descent and ascent of $S$-$r$-ideals in amalgamated algebras $H_1 \bowtie^f J$, three-way equivalence in trivial square-zero extensions $H \propto M$, and concrete non-vacuity witnesses on $\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$. |
| Section 4 (Thm. 4.1 – Cor. 4.1) | [`Papers/arxiv_2505_19198/Polynomials.lean`](Papers/arxiv_2505_19198/Polynomials.lean) | Characterization of Property A via polynomial content ideals, equivalence of Property A with polynomial $S$-$r$-ideal transfer when $S \subseteq \mathrm{reg}(H)$, polynomial transfer under the finite annihilator condition, proper-ideal characterization over $S$-$uz$-rings, and witnesses on $\mathbb{Z}/6\mathbb{Z}$ and $\mathbb{Z}/8\mathbb{Z}$. |
| Umbrella | [`Papers/arxiv_2505_19198.lean`](Papers/arxiv_2505_19198/) | Public re-export of all four modules for `Papers.arxiv_2505_19198`. |
