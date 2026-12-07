# Possible Sizes of Sumsets (`arXiv:2510.23022`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Isaac Rajagopal, *Possible Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026).

## Source & Attribution

- **Title**: *Possible Sizes of Sumsets*
- **Author(s)**: Isaac Rajagopal
- **Copyright**: Copyright © 2026 Isaac Rajagopal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23022 (`arXiv:2510.23022v3`); DOI: https://doi.org/10.19086/da.165102; Discrete Analysis (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in this formalization is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no external axioms or axiomatized theorems are introduced.

- All main theorems and lemmas of the paper — Theorem `mainthm` (Section 2, excluding $\Delta_{h,k}$ via diameter control and Lev's sumset lower bound), Theorem `thmh3` (Section 3, exact characterization of $\mathcal{R}(3,k)$ for $k > 2$), Proposition `lemmaQuadratic` (Section 4.1–4.2, filling sets up to $k^h / 4^{2h^2}$), Proposition `lemmaMain` (Section 4.3, hypercube IVT and generating functions for dense–sparse unions covering $[\varepsilon k^h, \binom{h+k-1}{h}]$), Remark `remarkasterisk` ($k_h \le 2^{20h^2}$), and Theorem `thmgeneralh` (Section 1 / `Finset.RajagopalAsymptoticRange`) — are proved completely under standard Lean axioms.
- The two open conjectures from Sections 1 and 5.2 (`mainconj` and `conjlargeh`) are formalized as named `Prop` definitions (`Finset.RajagopalFullRangeConjecture` and `Finset.RajagopalDiameterLowerBoundConjecture`) in `PaperLib.Combinatorics.Additive.SumsetRangeConjecture`, with base cases (`h = 1, 2`) proved unconditionally there and Section 5's conditional implications (`rajagopalFullRangeConjecture_iff_minimal_threshold`, `gap_implied_by_conjlargeh`, `fullRangeFormula_false_of_conjlargeh`) taking the relevant conjecture as an explicit `Prop` hypothesis.
- Section 5 computational remarks (brute-force small-case checks for $h + k < 12$), numerical plots (Figures 1–3), and open problems without stated proofs (Sections 5.3–5.5) are represented via the canonical restricted-sumset characterization (`Finset.restrictedSumsetSizeSet ℤ`) and proved bounds rather than external search data.

## Module Map

All declarations live inside `namespace Papers.arxiv_2510_23022`, re-exported by `Papers/arxiv_2510_23022.lean` on top of canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- `Papers/arxiv_2510_23022.lean`: Root module importing all 12 submodules.
- `Papers/arxiv_2510_23022/Basic.lean`: Trivial bounding interval (`trivial_bound`, endpoint realizations), missing-block properties (`rajagopalMissingSet_three`, `rajagopalMissingSet_card`, `mem_rajagopalMissingSet_bounds`), and monotone interval-union cardinality (`card_biUnion_Icc_int_of_strictMono`).
- `Papers/arxiv_2510_23022/ExcludedSizes.lean`: Section 2 diameter bounds (`lemma1`, `lemma2` via `Finset.lev_sumset_lower_bound`) and exclusion theorem (`mainthm`).
- `Papers/arxiv_2510_23022/ThreeFoldSumset.lean`: Section 3 sumset graph $\mathcal{G}_k$ (`graphRep`, `sumsetVertexSet`, `sumsetGraph`), base path (`lemmanew`), inductive path lifting (`thmh3_graph_connected`), and exact three-fold range (`thmh3`, `rajagopalThreeFoldRange_holds`).
- `Papers/arxiv_2510_23022/QuadraticRange.lean`: Section 4.1–4.2 $(h,d)$-filling sets (`IsFilling`), inductive filling construction (`lemmaauxilliary`), and lower quadratic/polynomial range (`lemmaQuadratic`).
- `Papers/arxiv_2510_23022/HypercubeAndGenFunc.lean`: Sections 4.3.1–4.3.2 discrete hypercube IVT (`lemmahypercubeIVT`), dimension reduction (`lemmadimension`, `mem_sumsetSizeSet_of_fin_pi`), disjoint union (`disjointUnion`), generating function (`genFunc`, `lemmagenfunc`), and asymptotic power-series calculus (`SeriesBigO`, `SeriesThetaPos`, `SeriesTruncEq`, `lemmaProductsofGenFuncs`).
- `Papers/arxiv_2510_23022/ComponentGenFuncs.lean`: Section 4.3.3 dense component sets $B_{j,\ell}$ (`denseSetB`, `lemmadense`) and sparse geometric component sets $S_{m,\ell}$, $T_{m,\ell}$ (`sparseSetS`, `sparseSetT`, `lemmaHSML_*`, `lemmaHTML_*`).
- `Papers/arxiv_2510_23022/SparseProductFormulas.lean`: Iterated disjoint-union embeddings (`sparseSetC`, `abSet`), truncated generating-function factorizations, and single-parameter difference formulas.
- `Papers/arxiv_2510_23022/SparseProductBounds.lean`: Quantitative power-series coefficient bounds for sparse products (`coeff_inv_one_sub_X_mul_X_pow_prod_bounds`, `card_nsmul_sparseSetC_le`).
- `Papers/arxiv_2510_23022/SparseStepBounds.lean`: Quantitative stepwise lower/upper bounds on $|h(B_{j,b} \sqcup C)|$ when incrementing $s_\mu$ or $t_\mu$.
- `Papers/arxiv_2510_23022/ConnectedFamilyDefs.lean`: `IsConnectedFamily` predicate and hypercube coordinate decoding (`abBounds`, `abPoint`, `abFamily`, `abCornerOne`, `abCornerLast`, update identities).
- `Papers/arxiv_2510_23022/ConnectedFamily.lean`: Section 4.3.4 verification of the hypercube IVT hypotheses and connectedness of $\mathcal{A}_b$ (`lemmaAb`).
- `Papers/arxiv_2510_23022/MainTheorem.lean`: Conclusion of Section 4.3.4 (`lemmaMain`), explicit threshold $2^{20h^2}$ (`remarkasterisk`), main asymptotic theorem (`thmgeneralh`, `rajagopalAsymptoticRange_holds`), and Section 5 future-direction results (`minimalThreshold`, `minimalThreshold_le_exp`, `rajagopalFullRangeConjecture_iff_minimal_threshold`, `rajagopalDiameterLowerBound_tight`, `gap_implied_by_conjlargeh`, `fullRangeFormula_false_of_conjlargeh`, `restrictedSumsetSizeSet_two_int`).
