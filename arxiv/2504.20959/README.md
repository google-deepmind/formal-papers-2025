# Digraph-Defined External Difference Families and New Circular External Difference Families

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sophie Huczynska, Christopher Jefferson, and Struan McCartney,
*"Digraph-defined external difference families and new circular external difference families"*,
`arXiv:2504.20959v2` (`arXiv:2504.20959v2`, revised 2025-10-31).

## Formalization Notes

The notes below record four minor statement and typographical discrepancies encountered while
formalizing Sophie Huczynska, Christopher Jefferson, and Struan McCartney, *"Digraph-defined
external difference families and new circular external difference families"*, `arXiv:2504.20959v2`
(`arXiv:2504.20959v2`, revised 2025-10-31; compiled source
`HucJefMcCPaper_revArxiv.tex`). None of these items affects the
validity of the paper's main theorems: in each case, both a counterexample to the literal phrasing
on genuine group/digraph carriers and the intended amended theorem are proved in Lean under
standard Lean axioms.

---

### 1. Scalar Multiplication of Internal and Self-Difference Multisets in $\mathbb{Z}_n$

- **Source location**: Section 5.1.2, Lemma 5.5(iii)(2) (`\label{lem:intdiffs}`,
  `HucJefMcCPaper_revArxiv.tex`, lines 526–531, specifically line 529 of `arXiv:2504.20959v2`).
- **Source statement**: For $n \in \mathbb{N}$, $G = \mathbb{Z}_n$, a subset $A \subseteq G$, and
  $\alpha \in G$, item (iii)(2) states
  $$\Delta(\alpha A) = \alpha(\Delta(A)) \quad\text{and}\quad \Delta(\alpha A, \alpha A) = \alpha(\Delta(A, A)).$$
- **Explanation**: Because $\alpha A = \{\alpha a : a \in A\}$ is defined as a *subset* of
  $\mathbb{Z}_n$ rather than a multiset, left multiplication by a non-unit $\alpha \in \mathbb{Z}_n$
  need not be injective on $A$. When distinct elements of $A$ have the same image under
  $x \mapsto \alpha x$, the subset $\alpha A$ has strictly smaller cardinality than $A$, so
  $|\Delta(\alpha A)|$ and $|\Delta(\alpha A, \alpha A)|$ are strictly smaller than
  $|\alpha(\Delta(A))|$ and $|\alpha(\Delta(A, A))|$. Note that in the proof of Theorem 5.6(ii)
  (`\label{thm:m=4}`, line 598), scalar multiplication is applied to $\alpha = l$ on the interval
  $[0, l/d]$ inside $\mathbb{Z}_{4l^2 + 1}$, where $x \mapsto l x$ is injective (indeed $l$ is a
  unit modulo $4l^2 + 1$ since $(-4l) l \equiv -4l^2 \equiv 1 \pmod{4l^2 + 1}$), so Theorem 5.6(ii)
  is completely unaffected.
- **Lean counterexamples** (`Papers/arxiv_2504_20959/InequivalentCEDF.lean`):
  - `Papers.arxiv_2504_20959.not_addInternalDiffMultiset_image_mul_zmod4`: in `ZMod 4` with
    $A = \{0, 2\}$ and $\alpha = 2$, $\alpha A = \{0\}$ has empty internal difference multiset
    whereas $\alpha(\Delta(A)) = \{0, 0\}$.
  - `Papers.arxiv_2504_20959.not_addDiffMultiset_image_mul_zmod4`: for the same $A = \{0, 2\}$
    and $\alpha = 2$ in `ZMod 4`, $|\Delta(\alpha A, \alpha A)| = 1 \neq 4 = |\alpha(\Delta(A, A))|$.
- **Amended statements** (`Papers/arxiv_2504_20959/InequivalentCEDF.lean`):
  - `Papers.arxiv_2504_20959.addInternalDiffMultiset_image_mul_of_injOn` and
    `Papers.arxiv_2504_20959.addDiffMultiset_image_mul_of_injOn`: both identities hold whenever
    `Set.InjOn (α * ·) (A : Set (ZMod n))` (and in particular when `IsUnit α`, via
    `addInternalDiffMultiset_image_mul_of_isUnit` and `addDiffMultiset_image_mul_of_isUnit`).
  - `Papers.arxiv_2504_20959.forall_addDiffMultiset_image_mul_eq_iff_isUnit`: for $0 < n$, the
    self-difference scaling identity holds for *all* subsets $A \subseteq \mathbb{Z}_n$ if and only
    if `IsUnit α`.

---

### 2. Multiplicity Parameter and Family Label in the $\mathrm{GF}(243)$ Star Example

- **Source location**: Section 6, Example 6.1 (`HucJefMcCPaper_revArxiv.tex`, lines 668–670,
  specifically line 669 of `arXiv:2504.20959v2`).
- **Source statement**: For the cyclotomic classes $\mathcal{A} = \{C_i^{11} : 0 \le i \le 10\}$ of
  order $11$ in $\mathrm{GF}(243)$ forming a $(243, 11, 22, 20)$-SEDF, line 669 writes that
  $(C_0^{11}, \dots, C_{i-1}^{11}, C_{i+1}^{11}, \dots, C_{10}^{11}; C_i^{11})$ is a
  "$(243, 11, 22, 2; K_{10,1}^*)$-CEDF" for each $0 \le i \le 10$.
- **Explanation**: By the SEDF-to-star framework equivalence in Section 3 (`\label{main:EDFs}`,
  line 159), an $(n, m, l, \lambda)$-SEDF yields an $(n, m, l, \lambda; K_{m-1, 1}^*)$-EDF with the
  *same* multiplicity $\lambda = 20$ rather than $\lambda = 2$, and the resulting digraph-defined
  family is a $K_{10,1}^*$-EDF rather than a CEDF. Counting differences confirms that $K_{10,1}^*$
  has $10$ directed arcs, contributing $10 \times 22^2 = 4840 = 20 \times (243 - 1)$ elements,
  whereas $\lambda = 2$ would give $2 \times 242 = 484$.
- **Lean counterexamples** (`Papers/arxiv_2504_20959/GF243.lean`):
  - `Papers.arxiv_2504_20959.not_isDigraphEDF_orientedCompleteBipartite_243_two`: no family of
    $11$ subsets of size $22$ in any finite additive group of order $243$ can form a
    $(243, 11, 22, 2; K_{10,1}^*)$-EDF.
  - `Papers.arxiv_2504_20959.not_isCEDF_243_eleven_twentytwo_two` and
    `Papers.arxiv_2504_20959.not_isCEDF_243_eleven_twentytwo_twenty`: no family of $11$ subsets
    of size $22$ in a group of order $243$ can be a `c`-CEDF with $\lambda = 2$ or $\lambda = 20$.
- **Amended statements** (`Papers/arxiv_2504_20959/GF243.lean`):
  - `Papers.arxiv_2504_20959.isSEDF_cyclotomicBlocks_243` and
    `Papers.arxiv_2504_20959.exists_isSEDF_galoisField_243`: the cyclotomic classes of order $11$
    in any finite field of order $243$ (in particular `GaloisField 3 5`) form a
    $(243, 11, 22, 20)$-SEDF.
  - `Papers.arxiv_2504_20959.isDigraphEDF_starBlocksAt_cyclotomicBlocks_243`: for every
    $i \in \{0, \dots, 10\}$, placing $C_i^{11}$ at the star center gives a
    $(243, 11, 22, 20; K_{10,1}^*)$-EDF.

---

### 3. Ambient Cyclic Group Subscript in the Undirected $K_{a,b}$ Corollary

- **Source location**: Section 6, final corollary (`HucJefMcCPaper_revArxiv.tex`, line 737 of
  `arXiv:2504.20959v2`).
- **Source statement**: "There exists a $(2l^2 ab + 1, a + b, l, 1; K_{a,b})$-EDF in
  $\mathbb{Z}_{l^2 ab + 1}$ for any $a, b, l \in \mathbb{N}$."
- **Explanation**: The ambient group subscript $\mathbb{Z}_{l^2 ab + 1}$ in the corollary statement
  is a typographical slip for $\mathbb{Z}_{2l^2 ab + 1}$, which is explicitly specified in both the
  introductory sentence (line 734: "an undirected construction in a larger cyclic group") and the
  proof (line 740: "We claim that this also forms the desired construction in
  $\mathbb{Z}_{2l^2 ab + 1}$"). For positive $a, b, l$, $|\mathbb{Z}_{l^2 ab + 1}| = l^2 ab + 1
  \neq 2l^2 ab + 1$; moreover, even with first parameter $l^2 ab + 1$, no
  $(l^2 ab + 1, a + b, l, 1; K_{a,b})$-EDF exists in $\mathbb{Z}_{l^2 ab + 1}$ because the $2ab$
  directed arcs of $K_{a,b}$ yield $2l^2 ab \neq l^2 ab$ differences.
- **Lean counterexamples** (`Papers/arxiv_2504_20959/BipartiteConstructions.lean`):
  - `Papers.arxiv_2504_20959.not_isDigraphEDF_completeBipartite_small_zmod` and
    `Papers.arxiv_2504_20959.not_isDigraphEDF_completeBipartite_same_zmod`: for all $0 < a$,
    $0 < b$, $0 < l$, neither a $(2l^2 ab + 1, a + b, l, 1; K_{a,b})$-EDF nor an
    $(l^2 ab + 1, a + b, l, 1; K_{a,b})$-EDF exists in `ZMod (l ^ 2 * a * b + 1)`.
- **Amended statements** (`Papers/arxiv_2504_20959/BipartiteConstructions.lean`):
  - `Papers.arxiv_2504_20959.isDigraphEDF_undirectedBipartiteZModBlocks` and
    `Papers.arxiv_2504_20959.exists_isDigraphEDF_completeBipartite_zmod`: for all $0 < a$,
    $0 < b$, $0 < l$, `undirectedBipartiteZModBlocks a b l` forms a
    $(2l^2 ab + 1, a + b, l, 1; K_{a,b})$-EDF in `ZMod (2 * l ^ 2 * a * b + 1)` that is not an
    oriented $K_{a,b}^*$-EDF for any $\lambda$
    (`Papers.arxiv_2504_20959.not_isDigraphEDF_oriented_undirectedBipartiteZModBlocks`).

---

### 4. Even-Index Halving in the Section 7 Star-to-Cycle Construction

- **Source location**: Section 7 (`Further work`, `HucJefMcCPaper_revArxiv.tex`, line 762 of
  `arXiv:2504.20959v2`).
- **Source statement**: "for even $m$, any star-defined $(n, m/2 + 1, l, \lambda; K_{m/2, 1})$-EDF
  $(A_0, \dots, A_{m/2 - 1}; A_{m/2})$ is an example of an adjacent-disjoint CEDF, namely the
  $(n, m, l, \lambda; C_m^*)$-EDF given by $(B_0, \dots, B_{m-1})$ where $B_i = A_i$ for even $i$
  and $B_i = A_{m/2}$ for odd $i$."
- **Explanation**: A $(n, m/2 + 1, l, \lambda; K_{m/2, 1})$-EDF has leaf sets $A_0, \dots,
  A_{m/2 - 1}$ and star center $A_{m/2}$. Writing $B_i = A_i$ instead of $B_i = A_{i/2}$ for even
  $i \in \{0, 2, \dots, m - 2\}$ sets $(B_0, B_1, B_2, B_3) = (A_0, A_2, A_2, A_2)$ when $m = 4$
  (omitting $A_1$ and placing the nonempty block $A_2$ on both endpoints of the directed edge
  $(1, 2) \in \overrightarrow{E}(C_4^*)$, which introduces $0 \in \Delta(B_2, B_1)$), and exceeds
  the index bound $m/2$ at $i = m - 2$ when $m \ge 6$. In the immediately following sentence of
  line 762, the authors' $\mathbb{Z}_{19}$ example with $m = 4$ assigns
  $B_0 = \{1, 5, 16\} = A_0$, $B_1 = B_3 = \{2, 8, 11\} = A_2$, and $B_2 = \{4, 10, 17\} = A_1$,
  matching the intended formula $B_i = A_{i/2}$ for even $i$.
- **Lean counterexamples** (`Papers/arxiv_2504_20959/AdjacentDisjoint.lean`):
  - `Papers.arxiv_2504_20959.not_isMulAdjacentDisjointDigraphEDF_literalEvenFour` (and additive
    `not_isAdjacentDisjointDigraphEDF_literalEvenFour`): for any $3$-block family $A$ with
    $A_2 \neq \emptyset$, the literal tuple $(A_0, A_2, A_2, A_2)$ is never an adjacent-disjoint
    $C_4^*$-EDF.
  - `Papers.arxiv_2504_20959.not_isAdjacentDisjointDigraphEDF_zmod19EvenLiteralBlocks`: concrete
    refutation for the paper's $\mathbb{Z}_{19}$ star family.
- **Amended statements** (`Papers/arxiv_2504_20959/AdjacentDisjoint.lean`):
  - `Papers.arxiv_2504_20959.isMulAdjacentDisjointDigraphEDF_starToCycleBlocks`,
    `Papers.arxiv_2504_20959.isMulAdjacentDisjointDigraphEDF_starToCycleBlocksEven` (and additive
    versions): setting $B_i = A_{i/2}$ for even $i$ and $B_i = A_{m/2}$ for odd $i$ maps every
    $(n, m/2 + 1, l, \lambda; K_{m/2, 1})$-EDF to an adjacent-disjoint $(n, m, l, \lambda; C_m^*)$-EDF
    for all even $m > 1$, instantiated in $\mathbb{Z}_{19}$ by
    `Papers.arxiv_2504_20959.isAdjacentDisjointDigraphEDF_zmod19AdjDisjointBlocks`.

## Source & Attribution

- **Title**: *Digraph-defined external difference families and new circular external difference families*
- **Author(s)**: Sophie Huczynska, Christopher Jefferson, Struan McCartney
- **Copyright**: Copyright © 2025 Sophie Huczynska, Christopher Jefferson, Struan McCartney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.20959 (`arXiv:2504.20959v2`, `arXiv:2504.20959v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, corollaries, constructions, subtraction tables, and concrete
examples across Sections 2–7 of `arXiv:2504.20959v2` are formalized inside
`namespace Papers.arxiv_2504_20959` (exported via `Papers/arxiv_2504_20959.lean`) in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
external axioms. Four minor typographical and domain adjustments in auxiliary statements and
examples are documented with formal counterexamples and amended theorems in
`## Formalization Notes`.

Core definitions and general structural theorems are stated for arbitrary finite groups (`[Group G]
[Fintype G]`) with `@[to_additive]` specializations for additive groups (`[AddGroup G]
[Fintype G]`), accommodating both the paper's additive abelian constructions ($\mathbb{Z}_n$,
$\mathbb{Z}_M \times \mathbb{Z}_2$, finite fields $\mathrm{GF}(q)$) and its non-abelian
dihedral construction ($D_{28} \cong \mathrm{DihedralGroup}\ 14$).

## Section-to-Module Mapping

| Paper Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (`Background`) & Section 3 (`A new viewpoint`) | `Papers/arxiv_2504_20959/Defs.lean` | `IsMulEDF` / `IsEDF`, `IsMulSEDF` / `IsSEDF`, `IsMulCEDF` / `IsCEDF`, `cedf_diffMultiset_eq_gcd_sum`, `IsMulSCEDF` / `IsSCEDF`, `IsMulDigraphEDF` / `IsDigraphEDF`, standard digraphs (`K_m`, `K_m^*`, `C_m`, `C_m^*`, `K_{a,b}`, `K_{a,b}^*`), all five framework equivalences, `ZMod 17` and `ZMod 13` examples, and orientation theorems `IsMulDigraphEDF.toDigraph_of_isOrientationOf` & `IsMulDigraphEDF.even_and_orientation_of_mulDiffMultiset_comm` |
| Section 4 (`H` complete) & Section 5.2 (`H` undirected cycle) | `Papers/arxiv_2504_20959/Cyclotomic.lean` | Primitive elements `IsPrimitiveElement` and cyclotomic classes `cyclotomicClass`, `isDigraphEDF_cyclotomicBlocks_complete`, `neg_one_mem_cyclotomicClass_zero`, `isDigraphEDF_cyclotomicBlocks_tournament`, `isCEDF_cyclotomicBlocks`, `isDigraphEDF_evenCyclotomicBlocks_cycle_and_not_isCEDF`, and `GF(13)`, `GF(19)`, `ZMod 13`, `ZMod 11` examples |
| Section 5.1.1 (Non-cyclic abelian & non-abelian CEDFs) | `Papers/arxiv_2504_20959/NonCyclicCEDF.lean` | Infinite family `nonCyclicBlocks` of $(3l^2 + 1, 3, l, 1)$-CEDFs in non-cyclic, non-elementary-abelian `ZMod ((3l^2 + 1) / 2) × ZMod 2` for $l \equiv 3 \pmod 4$ (`isCEDF_nonCyclicBlocks`, `not_isAddCyclic_nonCyclicGroup`, `exists_prime_nsmul_ne_zero_nonCyclicGroup`), $l = 3$ and $l = 7$ instantiations and subtraction tables, and the non-abelian $(28, 3, 3, 1)$-CEDF `dihedral28Blocks` in `DihedralGroup 14` (`isMulCEDF_dihedral28Blocks`) |
| Section 5.1.2 (Inequivalent CEDFs in cyclic groups) | `Papers/arxiv_2504_20959/InequivalentCEDF.lean` | CEDF equivalence `AreEquivalentCEDF` and `AreEquivalentZModCEDF` (`areEquivalentCEDF_zmod_iff`), interval difference multiplicity bounds, $(4l^2 + 1, 4, l, 1)$-CEDFs `fourBlockCEDF l d` (`isCEDF_fourBlockCEDF`, `\label{thm:m=4}`(i)), pairwise inequivalence for distinct non-complementary proper divisors (`not_areEquivalentCEDF_fourBlockCEDF`, `exists_nonEquivalent_fourBlockCEDF_of_composite`, `\label{thm:m=4}`(ii)), and `ZMod 65` examples |
| Section 6 (`GF(243)` star SEDF example) | `Papers/arxiv_2504_20959/GF243.lean` | $(243, 11, 22, 20)$-SEDF formed by cyclotomic classes of order $11$ in finite fields of order $243$ (`isSEDF_cyclotomicBlocks_243`, `exists_isSEDF_galoisField_243`) and induced $(243, 11, 22, 20; K_{10,1}^*)$-EDFs (`isDigraphEDF_starBlocksAt_cyclotomicBlocks_243`) |
| Section 6 (`GSEDF` / `GEDF` characterizations) | `Papers/arxiv_2504_20959/CompleteBipartite.lean` | `IsMulGSEDF` / `IsGSEDF`, `IsMulGEDF` / `IsGEDF`, constructive block-partition lifts, and `List.TFAE` characterizations of $K_{a,b}^*$-EDFs (`tfae_exists_isMulDigraphEDF_orientedCompleteBipartite`) and $K_{a,b}$-EDFs (`tfae_exists_isMulDigraphEDF_completeBipartite`) |
| Section 6 (Cyclic & finite-field $K_{a,b}^*$ and $K_{a,b}$ families) | `Papers/arxiv_2504_20959/BipartiteConstructions.lean` | Two-set GSEDFs `hucPatGSEDFBlocks` (`isGSEDF_hucPatGSEDFBlocks`), $(l^2 ab + 1, a + b, l, 1; K_{a,b}^*)$-EDFs in `ZMod (l^2 ab + 1)` (`isDigraphEDF_orientedBipartiteZModBlocks`), quadratic-residue SEDFs for $q \equiv 1 \pmod 4$ (`isSEDF_quadraticResiduesBlocks_of_mod_four_eq_one`), `ZMod 37` and `ZMod 13` examples, and $(2l^2 ab + 1, a + b, l, 1; K_{a,b})$-EDFs in `ZMod (2l^2 ab + 1)` (`isDigraphEDF_undirectedBipartiteZModBlocks`, `not_isDigraphEDF_oriented_undirectedBipartiteZModBlocks`) |
| Section 7 (`Further work`: adjacent-disjoint EDFs) | `Papers/arxiv_2504_20959/AdjacentDisjoint.lean` | `IsMulAdjacentDisjointDigraphEDF` / `IsAdjacentDisjointDigraphEDF`, automatic arcwise disjointness `IsMulAdjacentDisjointDigraphEDF.disjoint_of_adj`, even-cycle star-to-cycle construction `isMulAdjacentDisjointDigraphEDF_starToCycleBlocksEven`, and the `ZMod 19` $(19, 4, 3, 2; C_4^*)$ example `isAdjacentDisjointDigraphEDF_zmod19AdjDisjointBlocks` |
