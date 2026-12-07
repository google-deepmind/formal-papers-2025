# An Infinite Library (`arXiv:2508.13325v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Infinite Library*
- **Author(s)**: Klaas Pieter Hart
- **Copyright**: Copyright © 2025 Klaas Pieter Hart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13325 (`arXiv:2508.13325v1`, dated 18 August 2025); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, unconditional Lean 4 formalization of Klaas Pieter Hart, *An Infinite Library* (`arXiv:2508.13325v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external custom axioms.

Every definition, lemma, proposition, theorem, and mathematical remark in the paper is formalized on canonical topological and order-theoretic carriers (`TopologicalSpace.NiemytzkyPlane`, `TopologicalSpace.IsFσ`, `Quotient`, `TopologicalSpace.Opens`, `TopologicalSpace.zeroSets`, `TopologicalSpace.cozeroSets`, `TopologicalSpace.CozeroOpens`, `TopologicalSpace.IsCanonicalDMCompletionOfCozero`, and `DedekindCut`):

1. **The Niemytzki plane and boundary continuity**: the $2^{-n}$-indexed basic neighborhoods $U(x, y, n)$, punctured tangent discs $U'(x, n)$, and boundary basic neighborhoods $U(x, n)$ on the Niemytzki plane $N$; open-inseparability and continuous-function inseparability of the irrational and rational axis sets $P$ and $Q$; punctured tangent-disc covering identities along convergent sequences and dense subsets; quantitative Baire-category equivalences between vanishing of a continuous map $f : N \to [0, 1]$ on a dense $G_\delta$-subset of $\mathbb{R}$ and vanishing of rational boundary infima on open intervals; and proof that every closed subset of $N$ is a $G_\delta$-set.
2. **Jones's Book $B$ and $B \cup \{\infty\}$**: the quotient space $B$ obtained from $N \times \mathbb{N}$ by alternately sewing sheets $(q, 0, n) \sim (q, 0, n + 1)$ along $q \in \mathbb{Q}$ for even $n$ and $(p, 0, n) \sim (p, 0, n + 1)$ along irrational $p$ for odd $n$; inductive propagation of zeros across all sheets onto a single dense $G_\delta$-subset of $\mathbb{R}$; closedness of the quotient map $\pi : (N \times \mathbb{N}) \cup \{\infty\} \to B \cup \{\infty\}$; proof that $B \cup \{\infty\}$ is first-countable and $T_3$ (regular and $T_1$) without being completely regular, with every open set $F_\sigma$ and every closed set $G_\delta$; and proof that every singleton except $\{\infty\}$ is a zero-set whereas $\{\infty\}$ is not a zero-set of $B \cup \{\infty\}$.
3. **The Infinite Library $L$ and cozero completion sharpness**: the quotient space $L$ obtained from $(N \times \mathbb{N} \times \mathbb{N}) \cup \{\infty\}$ with diagonal tail neighborhoods $V_k = \{\infty\} \cup \bigcup_{m \ge k} \bigcup_{n \ge k} N \times \{(m, n)\}$ by applying Jones's sewing construction to each column $m \in \mathbb{N}$; proof that $L$ decomposes into pairwise disjoint clopen books $B_m$ together with $\infty$, is first-countable and $T_3$ without being completely regular, has every singleton as a zero-set (with $\{\infty\}$ cut out by the continuous map taking value $2^{-m}$ on $B_m$ and $0$ at $\infty$), and has every closed set as a $G_\delta$-set; together with Bezhanishvili's characterization of when $\mathrm{O}(X)$ is the Dedekind–MacNeille completion of $\mathrm{Coz}(X)$ and the proof that $L$ witnesses its sharpness on regular spaces.

## Section-to-Module Mapping

| Paper Section (`library.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`\label{sec.Niemytzki}`: `lemma:seq`, `lemma:interval`, `lemma.PtoQ`, `lemma.QtoP`) & Section 2 (`lemma:Nperfect`) | `Papers/arxiv_2508_13325/Niemytzki.lean` | `upperBasicNhds`, `openTangentDisc`, `axisBasicNhds`, `irrationalAxis`, `rationalAxis`, `not_disjoint_isOpen_irrationalAxis_rationalAxis`, `not_separated_continuous_irrationalAxis_rationalAxis`, `openTangentDisc_subset_iUnion_of_tendsto`, `iUnion_openTangentDisc_Icc_eq`, `sInf_ratBoundaryValues_eq_zero_of_isGδ_dense`, `exists_isGδ_dense_subset_boundary_zero`, `isGδ_of_isClosed_niemytzkyPlane` |
| Section 2 (`\label{sec.book}`, lines 244–283: construction of $B$ and `\label{rem:Gdelta}`) | `Papers/arxiv_2508_13325/Book.lean` | `Book`, `bookQuotient`, `bookRationalSeam`, `bookIrrationalSeam`, `isClosedMap_bookQuotient`, `instT35SpaceBook`, `singleton_mem_zeroSets_book`, `book_even_inf_zero_and_odd_gdelta`, `exists_isGδ_dense_book_zero`, `exists_isGδ_dense_book_zero_on_Ioo` |
| Section 2 (`\label{sec.book}`, lines 285–368: `\label{lemma:piclosed}`, Remark 2.6 on $\{\infty\}$) | `Papers/arxiv_2508_13325/BookInfty.lean` | `PreBookInfty`, `BookInfty`, `isClosedMap_bookInftyQuotient`, `instT3SpaceBookInfty`, `not_completelyRegularSpace_bookInfty`, `isFSigma_of_isOpen_bookInfty`, `isGδ_of_isClosed_bookInfty`, `singleton_bookInftyPt_notMem_zeroSets`, `singleton_mem_zeroSets_of_ne_bookInftyPt`, `singleton_mem_zeroSets_bookInfty_iff` |
| Section 3 concluding remark (lines 435–444: lattice $\mathrm{O}(X)$, $\mathrm{Coz}(X)$, Dedekind–MacNeille completion, recalled from `PaperLib.Topology.Compactification.CozeroCompletion`) | `Papers/arxiv_2508_13325/CozeroCompletion.lean` | `opens_coe_sSup_and_sInf`, `CozeroOpens`, `IsCanonicalDMCompletionOfCozero`, `isCanonicalDMCompletionOfCozero_iff_exists_orderIso`, `isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets`, `isCanonicalDMCompletionOfCozero_iff`, `exists_orderIso_dedekindCut_cozeroOpens_iff`, `exists_not_t0Space_isCanonicalDMCompletionOfCozero_not_singleton_zeroSets` |
| Abstract, Introduction, Section 3 (`\label{sec.library}`: Propositions 3.1 & 3.2, Theorem 3.3, sharpness in Remark 3.4) | `Papers/arxiv_2508_13325/Library.lean` | `PreLibrary`, `Library`, `libraryBook`, `isClosedMap_libraryQuotient`, `instFirstCountableTopologyLibrary`, `regularSpace_and_not_completelyRegularSpace_library`, `exists_continuous_unitInterval_of_ne_libraryInfty`, `libraryInftyZeroMap`, `singleton_mem_zeroSets_library`, `isGδ_of_isClosed_library`, `library_main_theorem`, `library_firstCountable_t3_summary`, `not_isCanonicalDMCompletionOfCozero_library`, `exists_t3Space_singleton_zeroSets_not_dmCompletion`, `exists_t3Space_singleton_zeroSets_not_exists_orderIso_dmCompletion` |
| Umbrella re-export | `Papers/arxiv_2508_13325.lean` | Re-exports all five modules above |

## Formalization Notes

None.
