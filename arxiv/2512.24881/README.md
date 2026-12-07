# Totally Compatible Structures on the Radical of an Incidence Algebra (`arXiv:2512.24881`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Totally compatible structures on the radical of an incidence algebra* by
Mykola Khrypchenko (`arXiv:2512.24881`).

## Source & Attribution

- **Title**: *Totally compatible structures on the radical of an incidence algebra*
- **Author(s)**: Mykola Khrypchenko (Universidade Federal de Santa Catarina)
- **Copyright**: Copyright © 2026 Mykola Khrypchenko (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2512.24881 (`arXiv:2512.24881v4`; staged TeX source
  `jonas17807.tex`); published in *JoNAS — Journal of Non-Associative Structures*,
  Volume 1 (2026), Issue 1 (March 31, 2026), `jonas:17219`, DOI:
  https://doi.org/10.46298/jonas.17219 (`10.46298/jonas.17219`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work is provided
  "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2512_24881.lean` and
  `Papers/arxiv_2512_24881/*.lean`), `formalization.yaml`, and `README.md` constitute an
  AI-generated Lean 4 mathematical formalization adapted from the source article; no endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, remark, lemma, proposition, theorem, corollary, and poset example in
Sections 1–5 of `arXiv:2512.24881v4` (`jonas17807.tex`) is formalized over an arbitrary
field `K` and finite poset `X` strictly inside `namespace Papers.arxiv_2512_24881` (reusing the
ring- and module-general compatibility theory over arbitrary commutative rings in
`PaperLib.Algebra.NonAssoc.Compatible`, the incidence-algebra radical theory in
`PaperLib.Order.MobiusInversion.Radical`, the strictly upper triangular matrix characterization in
`PaperLib.RingTheory.Nilpotent.UpperTriangular`, and the interval-length bridge in
`PaperLib.Order.Lattice.ModularIntervalLength`). Items (i), (ii), and (vii) of Example 3.13
(unital algebras, null algebras, and strictly upper triangular matrix algebras
$UT_n(K) \cong J(I(\mathrm{Fin}\,n, K))$) are formalized directly; items (iii)–(vi) and (viii) of
Example 3.13 summarize results from prior articles (`Khr2024`) for motivation rather than proving
new theorems in this paper, and Section 6 poses an open characterization problem rather than a
theorem.

## Mathematical Overview

Let $(X, \le)$ be a finite partially ordered set and $K$ an arbitrary field. In `Mathlib`, the
incidence algebra $I(X, K)$ is `IncidenceAlgebra K X`, and its genuine Jacobson radical
`Ring.jacobson (IncidenceAlgebra K X)` forms the non-unital $K$-subalgebra
`Papers.arxiv_2512_24881.jacobsonRadical K X` consisting of all incidence functions vanishing on
the diagonal, spanned over $K$ by the strict matrix units $e_{xy}$
(`Papers.arxiv_2512_24881.radBasis`) for $x < y$.

Two associative $K$-bilinear multiplications $\cdot_1, \cdot_2$ on a $K$-vector space are
*totally compatible* if all four parenthesizations $(a \cdot_1 b) \cdot_2 c$,
$(a \cdot_2 b) \cdot_1 c$, $a \cdot_1 (b \cdot_2 c)$, and $a \cdot_2 (b \cdot_1 c)$ coincide. On an
associative algebra $(A, \cdot)$, a totally compatible structure is *proper* if it decomposes as
$*_\varphi + \bullet$, where $a *_\varphi b = \varphi(a \cdot b)$ is determined by an element
$\varphi \in \Gamma(A)$ of the centroid and $\bullet$ is an associative annihilator-valued product
($A \bullet A \subseteq \mathrm{Ann}(A, \cdot)$ and $A \cdot A \subseteq \mathrm{Ann}(A, \bullet)$).

This formalization establishes (all declarations in `namespace Papers.arxiv_2512_24881`):

1. **General compatibility, annihilator-valued, and proper structures (`GeneralTheory.lean`)**:
   1-to-1 recalls of Sections 1.1–1.2, 2, 3, Remark 4.2, and Lemma 5.7 from
   `PaperLib.Algebra.NonAssoc.Compatible`, together with the Lemma 2.1 counterexample
   (`exists_pairwise_totallyCompatible_linComb_not_compatible`), the interchangeability-without-
   compatibility witness (`exists_isInterchangeable_associative_not_isCompatibleAssoc`), and the
   Remark 3.7 non-associative annihilator-valued witness on the null algebra $K \times K$
   (`exists_isAnnihilatorValuedBilin_not_isAssociative`).
2. **Centroid and proper structures on $J(I(X, K))$ (`CentroidProper.lean`)**: Every centroid
   endomorphism $\varphi \in \Gamma(J(I(X, K)))$ decomposes as $\varphi_\sigma + \eta$ for a
   chain-constant map $\sigma : X^2_< \to K$ and an annihilator-valued linear map $\eta$
   (`isCentroidMap_jacobsonRadical_iff`), so proper totally compatible structures are precisely sums
   of an annihilator-valued structure and a linear combination of the $\sim$-class structures
   $*_{\mathcal{C}}$ for $\mathcal{C} \in X^2_< / {\sim}$
   (`isProperTotallyCompatibleStructure_jacobsonRadical_iff`,
   `isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul`).
3. **Complete classification of totally compatible structures on $J(I(X, K))$
   (`TripleClassMul.lean`, `Classification.lean`)**: Letting $\approx$ be the equivalence relation
   on $X^3_< = \{(x, y, z) : x < y < z\}$ generated by triples lying in a common chain, the totally
   compatible structures on $(J(I(X, K)), \cdot)$ are *precisely* sums of an annihilator-valued
   structure $\bullet$ and a $K$-linear combination of the structures $*_{\mathcal{C}}$
   ($e_{xy} *_{\mathcal{C}} e_{uv} = \delta_{yu} \mathbf{1}_{[(x, y, v)]_\approx = \mathcal{C}}
   e_{xv}$) as $\mathcal{C}$ ranges over $X^3_< / {\approx}$
   (`isTotallyCompatibleStructure_jacobsonRadical_iff`,
   `isTotallyCompatibleStructure_jacobsonRadical_iff_finsum`).
4. **Properness criterion, non-properness, and poset length $\le 2$ (`YPosets.lean`,
   `Examples.lean`, `Classification.lean`)**: If outer-pair $\sim$-equivalence implies triple
   $\approx$-equivalence on $X^3_<$, every totally compatible structure on $J(I(X, K))$ is proper
   (`forall_isTotallyCompatibleStructure_isProper_of_outerPair_imp_chained`, instantiated on all
   finite linear orders via `forall_isTotallyCompatibleStructure_isProper_of_linearOrder`, `Fin 4`,
   and the strictly upper triangular matrix algebra
   `forall_isTotallyCompatibleStructure_isProper_strictlyUpperTriangular`). On the $6$-element
   branching poset `YPoset6`, `yPoset6NonProperMul K` is totally compatible yet not proper; on the
   $5$-element poset `YPoset5`, all totally compatible structures are proper even though the
   outer-pair implication fails; and across all finite posets $X$, every totally compatible structure
   on $(J(I(X, K)), \cdot)$ is annihilator-valued if and only if $l(X) \le 2$
   (`forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff`,
   `forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff_krullDim`).

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Content |
| :--- | :--- | :--- |
| Sections 1.1–1.2, 2, 3, Rem. 4.2, Lem. 5.7 | `Papers/arxiv_2512_24881/GeneralTheory.lean` | 1-to-1 recalls of `PaperLib.Algebra.NonAssoc.Compatible` inside `Papers.arxiv_2512_24881`, Lemma 2.1 counterexample, interchangeability counterexample, and Remark 3.7 non-associative witness |
| Section 1.3, 4.2 (defs), 5.1 (defs) | `Papers/arxiv_2512_24881/PosetChains.lean` | Chain length `chainLength`, poset length `posetLength`, interval length `intervalLength` (bridged to `Order.krullDim` and `Order.intervalLength`), strict pairs `StrictPair` / $\sim$, chain-constant maps, and strict triples `StrictTriple` / $\approx$ |
| Section 1.4 | `Papers/arxiv_2512_24881/IncidenceRadical.lean` | Jacobson radical `jacobsonRadical` from `Ring.jacobson (IncidenceAlgebra K X)`, natural basis `radBasis`, $\mathrm{Ann}(J)$, $J^2$, and basis multiplication formulas |
| Section 5.2 (poset defs) | `Papers/arxiv_2512_24881/YPosets.lean` | Concrete branching benchmark posets `YPoset6`, `YPoset5`, `YPoset4`, poset lengths, extremal elements, $\sim$-equivalence, and $\approx$-class classifications |
| Section 4 (4.1–4.2) | `Papers/arxiv_2512_24881/CentroidProper.lean` | Chain-scaling centroid maps `chainCentroidMap`, full description of $\Gamma(J(I(X, K)))$, and basis and $\sim$-class descriptions of proper totally compatible structures |
| Section 5.1 (Lems. 5.3–5.5 & Prop. 5.6) | `Papers/arxiv_2512_24881/TripleClassMul.lean` | $\approx$-class structures $*_{\mathcal{C}}$ (`tripleClassMul`), mutual annihilation with $*_{\mathcal{D}}$ and annihilator-valued products, and sufficiency direction |
| Section 5.2 (Lems. 5.8–5.10, Prop. 5.11, Thm. 5.12, Prop. 5.19) | `Papers/arxiv_2512_24881/Classification.lean` | Basis localization, chain invariance, main classification theorem (`isTotallyCompatibleStructure_jacobsonRadical_iff`), and the $l(X) \le 2$ characterization (`forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff`) |
| Section 3 (Ex. 3.13(vii)), Section 5.2 (Cor. 5.13 & Exs. 5.15–5.17) | `Papers/arxiv_2512_24881/Examples.lean` | Outer-pair sufficient criterion for properness (with general finite linear-order, $UT_n(K)$, and `Fin 4` instantiations), non-proper structure on `YPoset6`, universal properness without the outer-pair criterion on `YPoset5`, and universal annihilator-valuedness on `YPoset4` |
| Umbrella export | `Papers/arxiv_2512_24881.lean` | Top-level public re-export of all modules for `arXiv:2512.24881v4` |

## Formalization Notes

Three minor statement discrepancies in `arXiv:2512.24881v4` (`jonas17807.tex`) were
identified during formalization. None affects the main classification theorem
(`isTotallyCompatibleStructure_jacobsonRadical_iff`) or the structural conclusions of the paper; each
is accompanied by a compiling standard-Lean-axioms counterexample and the sharp repaired statement:

1. **Diagonal associativity in Lemma 2.1 (`jonas17807.tex:183-185`, `arXiv:2512.24881v4`)**:
   Lemma 2.1 states that if $\{\cdot_i\}_{i \in I}$ are pairwise $\sigma$-matching (respectively,
   interchangeable or totally compatible) not-necessarily-associative bilinear products on $V$, then
   any two finite linear combinations of $\{\cdot_i\}_{i \in I}$ are $\sigma$-matching (respectively,
   interchangeable or totally compatible). While interchangeability is unconditionally preserved under
   distinct-index `Pairwise` (`isInterchangeable_sum_of_pairwise`), expanding $\sigma$-matching or
   total compatibility for $\sum_i \alpha_i \cdot_i$ and $\sum_j \beta_j \cdot_j$ leaves diagonal
   associator terms $\alpha_i \beta_i ((a \cdot_i b) \cdot_i c - a \cdot_i (b \cdot_i c))$ when
   $i = j$. Because Subsection 1.1 (`jonas17807.tex:108`) explicitly allows
   non-associative products and Lemma 2.2 (`:187-189`) and Proposition 5.11 (`:690-714`) apply pairwise
   compatibility to families containing non-associative products, distinct-index pairwise total
   compatibility alone does not preserve total compatibility or $\sigma$-matching:
   - **Counterexample**: `Papers.arxiv_2512_24881.exists_pairwise_totallyCompatible_linComb_not_compatible`
     (`Papers/arxiv_2512_24881/GeneralTheory.lean`) exhibits a two-element family on $K \times K$
     over any field $K$ that is pairwise totally compatible and $\sigma$-matching on distinct indices,
     while $1 \cdot \mu_1$ with itself fails both properties.
   - **Repaired statements**: `Papers.arxiv_2512_24881.isSigmaMatching_sum_of_forall` and
     `Papers.arxiv_2512_24881.isTotallyCompatible_sum_of_forall` (when compatibility holds on all
     pairs including $i = j$), and `Papers.arxiv_2512_24881.isSigmaMatching_sum_of_pairwise` and
     `Papers.arxiv_2512_24881.isTotallyCompatible_sum_of_pairwise` (when shared-support indices
     $\alpha_i \ne 0, \beta_i \ne 0$ are associative, which supplies Lemma 2.2 and Proposition 5.11).

2. **Omitted qualifier *proper* in Remark 4.9 (`jonas17807.tex:467-491`, `arXiv:2512.24881v4`)**:
   The concluding sentence of Remark 4.9 (`jonas17807.tex:490`) states that "the totally compatible structures on
   $(J(I(X, K)), \cdot)$ are exactly bilinear products $*$ that are sums of an annihilator-valued
   structure $\bullet$ on $(J(I(X, K)), \cdot)$ and a linear combination of the structures
   $*_{\mathcal{C}}$" ($\mathcal{C} \in X^2_< / {\sim}$), omitting the word *proper* before "totally
   compatible structures" (contrary to Example 5.15 of the same paper, Subsection 4.2's heading,
   Corollary 4.8, and Corollary 5.13's citation at line 735).
   - **Counterexample**: On `YPoset6` over any field $K$, `Papers.arxiv_2512_24881.yPoset6NonProperMul K`
     is totally compatible (`isTotallyCompatibleStructure_yPoset6NonProperMul`) yet cannot be
     expressed as $\bullet + \mathrm{lin}$ over $X^2_< / {\sim}$
     (`Papers.arxiv_2512_24881.not_exists_annihilatorValued_add_span_pairClassMul_yPoset6NonProperMul`
     and `Papers.arxiv_2512_24881.not_exists_annihilatorValued_add_finsum_pairClassMul_yPoset6NonProperMul`).
   - **Repaired statements**: `Papers.arxiv_2512_24881.isProperTotallyCompatibleStructure_iff_annihilatorValued_add_span_pairClassMul`
     and `Papers.arxiv_2512_24881.isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul`
     (`Papers/arxiv_2512_24881/CentroidProper.lean`), which characterize the *proper* totally
     compatible structures.

3. **Omitted transitive triples $(1, 3, 5)$ and $(1, 4, 6)$ in Examples 5.15 and 5.16 (`jonas17807.tex:767-777,816-822`, `arXiv:2512.24881v4`)**:
   The displayed lists of $X^3_<$ omit $(1, 3, 5)$ and $(1, 4, 6)$ in Example 5.15 (giving $|X^3_<| = 8$
   rather than $6$, with $e_{13} *_{\mathcal{C}} e_{35} = e_{15} \ne 0$ by associativity, rather
   than $0$) and omit $(1, 3, 5)$ in Example 5.16 (giving $|X^3_<| = 5$ rather than $4$). Because
   $(1, 3, 5) \in \mathcal{C}$ and $(1, 4, 6) \in \mathcal{D}$, the quotient $X^3_< / {\approx}$ and
   all structural conclusions remain unchanged.
   - **Verification**: `Papers.arxiv_2512_24881.card_strictTriple_yPoset6` (`= 8`),
     `Papers.arxiv_2512_24881.mk_chainedSetoid_yPoset6_p135`,
     `Papers.arxiv_2512_24881.mk_chainedSetoid_yPoset6_p146`,
     `Papers.arxiv_2512_24881.yPoset6NonProperMul_radBasis_p13_p35`,
     `Papers.arxiv_2512_24881.yPoset6NonProperMul_radBasis_p13_p35_ne_zero`,
     `Papers.arxiv_2512_24881.card_strictTriple_yPoset5` (`= 5`), and
     `Papers.arxiv_2512_24881.mk_chainedSetoid_yPoset5_p135`.
