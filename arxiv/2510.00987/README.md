# Joins of Closed Sublocales Are Not Always a Coframe

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Arrieta, *Joins of closed sublocales are not always a coframe*
(`arXiv:2510.00987v2`).

## Formalization Notes

Igor Arrieta, *Joins of closed sublocales are not always a coframe* (`arXiv:2510.00987v2`, DOI: `10.1007/s11083-025-09725-w`).

None.

## Source & Attribution

- **Title**: *Joins of closed sublocales are not always a coframe*
- **Author(s)**: Igor Arrieta
- **Copyright**: Copyright © 2026 Igor Arrieta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00987 (`arXiv:2510.00987`, `arXiv:2510.00987v2`); DOI: https://doi.org/10.1007/s11083-025-09725-w; *Order*, Volume 43, article number 15 (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, and remark in the compiled
paper (`joinscoframe.tex`) is proved in Lean 4 strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms,
external megatheorems, or unproved hypotheses.

Note on indexing convention: throughout Section 3.1 of the paper, $\mathbb{N} = \{1, 2, 3, \dots\}$
denotes positive integers (used in denominators $\pm \tfrac{1}{n}$), represented canonically in
Lean by `ℕ+`.

## Module Map

### Shared Point-Free Topology Prerequisites (`PaperLib/Order/Frame/`)

- `PaperLib/Order/Frame/ClosedJoin.lean`: Weakly subfit frames (`Order.IsWeaklySubfitFrame`),
  the Picado–Pultr pseudocomplement identity `aᶜ = sInf {x | x ⊔ a = ⊤}` and coframe-to-Boolean
  collapse, sublocale order-isomorphism transport (`OrderIso.sublocaleCongr`,
  `OrderIso.closedJoinCongr`), joins of closed sublocales (`Sublocale.IsClosedJoin`,
  `Sublocale.ClosedJoin`), and the Picado–Pultr–Tozzi theorem proving that `Sublocale.ClosedJoin L`
  is always a frame and is Boolean (and dual-isomorphic to `Heyting.Regular (Sublocale L)ᵒᵈ`) if and
  only if `L` is subfit.
- `PaperLib/Order/Frame/InducedSublocale.lean`: Induced spatial nuclei and sublocales
  (`TopologicalSpace.Opens.inducedNucleus`, `TopologicalSpace.Opens.inducedSublocale`), $T_D$
  spaces (`TopologicalSpace.IsTDSpace`), and the Banaschewski–Pultr theorem showing that `X` is a
  $T_D$ space if and only if `Opens.inducedSublocale` embeds `Set X` order-theoretically into
  `Sublocale (Opens X)`.

### Paper Formalization (`Papers/arxiv_2510_00987/`, `namespace Papers.arxiv_2510_00987`)

- `Papers/arxiv_2510_00987/MurchistonStanley.lean`:
  - Construction of $K(L) = \{(a, b) \in L \times B_L \mid a \le b\}$ (`MurchistonStanley L`), its
    subframe and arbitrary-meet closure inside `L × Heyting.Regular L`, order isomorphism with the
    `Sublocale.booleanization` presentation, congruence along frame order isomorphisms
    (`murchistonStanleyCongr`), and non-subfitness for every nontrivial frame `L`
    (`not_isSubfitFrame_murchistonStanley`).
- `Papers/arxiv_2510_00987/RealRegularOpenCounterexample.lean`:
  - **Lemma 3.1**: For every regular open $U \in \Omega(\mathbb{R})$,
    $U \cup \{0\} = \bigcap_{n \in \mathbb{N}^+} \mathrm{int}(\overline{U} \cup [-1/n, 1/n])
    = \bigcap_{n \in \mathbb{N}^+} (U \cup (-1/n, 1/n))^{**}$ and
    $U = \bigwedge_{n \in \mathbb{N}^+} (U \cup (-1/n, 1/n))^{**}$ in both $\Omega(\mathbb{R})$ and
    $B_{\Omega(\mathbb{R})}$ (`union_singleton_zero_eq_iInter_interior`,
    `union_singleton_zero_eq_iInter_compl_compl`,
    `opens_eq_iInf_sup_symmOpenBall_compl_compl`, `regular_eq_iInf_sup_symmOpenBallReg`).
  - **Proposition 3.2**: In $K(\Omega(\mathbb{R}))$,
    $(\mathbb{R} \setminus \{0\}, \mathbb{R}) \notin \bigvee_{n \in \mathbb{N}^+}
    \mathfrak{c}((-1/n, 1/n), (-1/n, 1/n))$ while joining
    $\mathfrak{c}(\mathbb{R} \setminus \{0\}, \mathbb{R})$ with that join yields all of
    $K(\Omega(\mathbb{R}))$ (`puncturedRealElem_notMem_iSup_closedSublocale`,
    `closedSublocale_puncturedRealElem_sup_iSup`).
- `Papers/arxiv_2510_00987/NotCoframeTheorem.lean`:
  - **Proposition 3.3 & Definition of symmetric locale**: Equivalence between weak
    subfitness of $\mathsf{S}_c(L)$ and containment of every proper open (or proper open dense)
    sublocale in a proper join of closed sublocales (`isWeaklySubfitFrame_closedJoin_tfae`,
    `IsSymmetricLocale`, `isSymmetricLocale_tfae`).
  - **Theorem 3.4**: $\mathsf{S}_c(K(\Omega(\mathbb{R})))$ is a weakly subfit frame
    (`isWeaklySubfitFrame_closedJoin_murchistonStanley_opens_real`,
    `isSymmetricLocale_murchistonStanley_opens_real`).
  - **Lemma 3.5 (Picado–Pultr)**: Pseudocomplement formula and coframe-to-Boolean
    collapse in weakly subfit frames (`Order.IsWeaklySubfitFrame.compl_eq_sInf`,
    `Order.IsWeaklySubfitFrame.sup_compl_eq_top_of_coframeMinimalAxioms`,
    `compl_eq_sInf_closedJoin_murchistonStanley_opens_real`).
  - **Corollary 3.6**: $\mathsf{S}_c(K(\Omega(\mathbb{R})))$ is not a coframe
    (`isEmpty_coframeMinimalAxioms_closedJoin_murchistonStanley_opens_real`,
    `not_coframe_of_le_iff_closedJoin_murchistonStanley_opens_real`,
    `not_completeDistribLattice_of_le_iff_closedJoin_murchistonStanley_opens_real`,
    `exists_not_iInf_sup_le_sup_sInf`).
- `Papers/arxiv_2510_00987/SymmetricSpaces.lean`:
  - Complete distributive lattice $U_c(X)$ (`ClosedUnion X`) of unions of closed subspaces and its
    order anti-isomorphism with saturated subsets (`ClosedUnion.orderIsoSaturatedDual`).
  - **Proposition 3.7**: Five-way equivalence characterizing symmetric (`R0Space X`) topological
    spaces via Booleanness and weak subfitness of $U_c(X)$ (`r0Space_closedUnion_tfae`).
  - **Remark 3.8**: On any $T_D$ space $X$, $U_c(X) \simeq \mathsf{S}_c(\Omega(X))$
    (`ClosedUnion.orderIsoClosedJoin`), $\mathsf{S}_c(\Omega(X))$ is a coframe
    (`exists_coframe_closedJoin_opens_of_isTDSpace`), and $X$ is symmetric (hence $T_1$) if and
    only if $\Omega(X)$ is a symmetric locale (`r0Space_iff_isSymmetricLocale_opens`,
    `t1Space_iff_isSymmetricLocale_opens`).
