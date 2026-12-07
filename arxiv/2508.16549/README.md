# A Groupoid Approach to the Study of Fuzzy Topological Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anjeza Krakulli and Elton Pasku, *"A groupoid approach to the study of fuzzy topological spaces"*, `arXiv:2508.16549v1` (`arXiv:2508.16549v1`, 2025-08-22).

## Formalization Notes

The notes below record one statement discrepancy encountered when formalizing `FT.tex` (`arXiv:2508.16549v1`, submitted 2025-08-22).

### 1. Section 4, Theorem 4.1(ii) (`FT.tex`, lines 831 and 858–865)

- **Compiled source statement (`FT.tex`, line 831)**:
  > *"For every fuzzy subset $F$, for every $y \in X$ and every constant path $c_{(z,\beta)}$ at some $(z,\beta)$ we have in particular that $\lbrack 1-F\rbrack(x, \lbrack c_{(z,\beta)}\rbrack)=(\lbrack F\rbrack(x, \lbrack c_{(z,\beta)}\rbrack))^{-1}$."*
  (The bound point variable is written $y$ in the quantifier and in the proof at lines 860–864, and $x$ in the displayed conclusion at line 831.)

- **Mathematical analysis**:
  By Lemma 4.6 (`FT.tex`, line 707), for any $y \in X$ and $(z, \beta) \in X \times [0, 1)$, the morphism $\lbrack F\rbrack(y, \lbrack c_{(z, \beta)}\rbrack)$ in $\pi(\pi^l(X \times [0, 1)))$ is the identity arrow $[c_{[p_0]}]$ at the object $[p_0] = [p_{F, (y, (z, \beta))}] \in \pi^l(X \times [0, 1))$, where $p_0(u) = H(\kappa(F(y), 1 - F(y))(u), (z, \beta))$ runs from $(z, (1 - F(y))\beta)$ to $(z, F(y)\beta)$.
  - In the proof (lines 862–863), $\pi(\boldsymbol{\iota})([c_{[p_0]}])$ is rewritten as $[c_{[p_0]}]^{-1}$.
  - By Lemma 4.5 (lines 689–690), however, $\pi(\boldsymbol{\iota})$ sends the identity arrow $[c_{[p_0]}]$ at $[p_0]$ to the identity arrow $[c_{[p_0^{-1}]}]$ at the reversed path class $[p_0^{-1}] = \boldsymbol{\iota}([p_0])$, whose initial point in $X \times [0, 1)$ is $(z, F(y)\beta)$.
  - Meanwhile, the groupoid inverse $([c_{[p_0]}])^{-1}$ of an identity arrow in $\pi(\pi^l(X \times [0, 1)))$ is $[c_{[p_0]}]$ itself, anchored at $[p_0]$ with initial point $(z, (1 - F(y))\beta)$.
  - Viewed in the total arrow space of $\pi(\pi^l(X \times [0, 1)))$, the two identity arrows coincide if and only if $[p_0^{-1}] = [p_0]$, which holds if and only if $\beta = 0$ or $F(y) = 1/2$.

- **Formalized repair and counterexample (`Papers/arxiv_2508_16549/LassoComplementFunctor.lean`)**:
  - **Amended functorial identities**: `Papers.arxiv_2508_16549.fuzzySubsetFunctor_compl_obj_eq` and `Papers.arxiv_2508_16549.fuzzySubsetFunctor_compl_id_mapTotal_eq` prove unconditionally that $\lbrack 1 - F\rbrack(y, \lbrack c_p\rbrack) = \pi(\boldsymbol{\iota})(\lbrack F\rbrack(y, \lbrack c_p\rbrack))$ on objects and total arrows, with both sides equal to identity morphisms in $\pi(\pi^l(X \times [0, 1)))$.
  - **Exact coincidence criterion**: `Papers.arxiv_2508_16549.fuzzySubsetFunctor_compl_id_total_eq_inv_iff` proves that in `Quiver.Total (FundamentalGroupoid (Quiver.Total (FundamentalGroupoid.Lasso (ProdSpace 𝒯))))`, literal equality between $\lbrack 1 - F\rbrack(y, \lbrack c_{(z, \beta)}\rbrack)$ and $(\lbrack F\rbrack(y, \lbrack c_{(z, \beta)}\rbrack))^{-1}$ holds if and only if $\beta = 0$ or $F(y) = 1/2$.
  - **Intended-domain counterexample**: `Papers.arxiv_2508_16549.lowenOmega_real_benchmark_and_compl_id_counterexample` instantiates $(X, \mathcal{T}) = (\mathbb{R}, \omega(\tau_{\mathbb{R}}))$ (`lowenOmega ℝ`), verifies all standing hypotheses of Sections 3–4 (`IsFuzzyTopology`, non-crispness, `Nontrivial`, `PathConnectedSpace`, `LocallyPathConnectedSpace`, and `TauCeti.IsTopologicalGroupoid`), and shows that for the open fuzzy subset $F \equiv 1/3$ at $y = 0$, $z = 0$, and $\beta = 1/2$, the total arrows of $\lbrack 1 - F\rbrack(0, \lbrack c_{(0, 1/2)}\rbrack)$ and $(\lbrack F\rbrack(0, \lbrack c_{(0, 1/2)}\rbrack))^{-1}$ are distinct.

## Source & Attribution

- **Title**: *A groupoid approach to the study of fuzzy topological spaces*
- **Author(s)**: Anjeza Krakulli, Elton Pasku
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2508.16549 (`arXiv:2508.16549v1`, `arXiv:2508.16549v1`); arXiv math.GN (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, corollaries, counterexamples, and theorems across Sections 1–4 of `arXiv:2508.16549v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or open-conjecture hypotheses. See `## Formalization Notes` for a statement note regarding constant paths in Section 4, Theorem 4.1(ii).

## Mathematical Overview & Module Mapping

For a fuzzy topological space $(X, \mathcal{T})$ in the sense of Chang (1968), the paper constructs initial topologies $\iota(\mathcal{T})$ on $X \times [0, 1)$ and $\iota_X(\mathcal{T})$ on $X$ via shifted evaluation maps $T^*(x, \alpha) = T(x) - \alpha$ and the second projection $\pi_2$ into the right-ray space $(-1, 1]_r$. Using the deformation retraction $H(t, (x, \alpha)) = (x, (1 - t)\alpha)$ onto $X \times \{0\} \simeq X$ and the Pakdaman–Shahini Lasso topology on the fundamental groupoid $\pi^l(X \times [0, 1))$, each fuzzy subset $F \in [0, 1]^X$ is represented by a covariant functor of groupoids $[F] : X \times \pi^l(X \times [0, 1)) \to \pi(\pi^l(X \times [0, 1)))$ whose composition with the path-reversal functor $\pi(\boldsymbol{\iota})$ characterizes Zadeh's complement $1 - F$.

### Supporting Infrastructure

- `PaperLib/AlgebraicTopology/FundamentalGroupoid/LassoTopology.lean`: open-cover Spanier subgroups $\pi_1(\mathcal{U}, x) \trianglelefteq \pi_1(Y, x)$, the Lasso fundamental groupoid `FundamentalGroupoid.Lasso Y` and its topological basis `Lasso.basicSet`, topological groupoid structure `TauCeti.IsTopologicalGroupoid (Lasso Y)` under `[LocallyPathConnectedSpace Y]` (together with sharpness of unit continuity on $\mathbb{Q}$), continuous functoriality `Lasso.mapTotal`, parametrized slice-path continuity `Lasso.sliceMap`, and homotopy pushforwards `Lasso.homotopyMap`.

### Paper Modules (`namespace Papers.arxiv_2508_16549`)

| Paper Section | Source Items (`FT.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Definition 1.1, crisp & Lowen $\omega(\tau)$ fuzzy topologies, four-constant complementation example | `Papers/arxiv_2508_16549/FuzzyTopologicalSpaces.lean` | `FuzzySubset`, `fuzzyCompl`, `IsFuzzyTopology`, `crispFuzzyTopology`, `UnitIntervalRight`, `lowenOmega`, `lowenInitialTop`, `fourConstFuzzyTopology`, `compl_preimage_ne_preimage_fuzzyCompl` |
| Section 2 | Equations (1)–(4), Counter Example 1, Definitions 2.1–2.5, Lemmas 2.1–2.3, Remark 2.1, Theorem 2.1 | `Papers/arxiv_2508_16549/FuzzyTopologicalSpaces.lean` | `HalfOpenUnit`, `psiStar`, `psiStarTop`, `threeConstFuzzyTopology`, `psiStar_fuzzyCompl_ne_compl_threeConst`, `RightIntervalSpace`, `iotaProdTop`, `iotaBaseTop`, `ProdSpace`, `BaseSpace`, `ZeroSlice`, `zeroSliceHomeomorph`, `retractHomotopy`, `exists_strong_deformation_retraction_zeroSlice`, `sigmaRetract`, `zeroSliceHomotopyEquiv` |
| Section 3 (paths & connectivity) | Lemmas 3.1–3.5, Proposition 3.1, Lemmas 3.6–3.13 & Remark 3.1 | `Papers/arxiv_2508_16549/ProductPathHomotopy.lean` | `horizontalLift`, `isOpenMap_sigmaRetract`, `locallyPathConnectedSpace_zeroSlice_iff`, `locallyPathConnectedSpace_baseSpace_iff`, `pathConnectedSpace_zeroSlice_iff`, `pathConnectedSpace_baseSpace_iff`, `kappa`, `slicePath`, `retractSlicePath`, `chiMap`, `retractSliceHomotopy`, `fiberPath`, `homotopic_chiTrace_conj`, `retractSlicePath_symm`, `retractSlicePath_trans`, `retractSlicePath_concat`, `retractSlicePath_chainTrans` |
| Section 3 (Lasso retraction) & Section 4 | Theorem 3.1, Corollary 3.1, Lemmas 4.1–4.6, Definition 4.1, Proposition 4.1, Theorem 4.1 | `Papers/arxiv_2508_16549/LassoComplementFunctor.lean` | `isTopologicalGroupoid_lasso_prodSpace`, `lassoZeroSliceInclusion`, `lassoRetractHomotopy`, `exists_strong_deformation_retraction_lassoZeroSlice`, `lassoSigmaMap`, `tildeChi`, `piLassoInvFunctor`, `fuzzyObjPath`, `fuzzySubsetFunctor`, `fuzzySubsetFunctor_comp_piLassoInvFunctor_eq_iff`, `fuzzySubsetFunctor_compl_obj_eq`, `fuzzySubsetFunctor_compl_id_mapTotal_eq`, `fuzzySubsetFunctor_compl_id_total_eq_inv_iff`, `baseSpaceLowenOmegaHomeomorph`, `lowenOmega_real_benchmark_and_compl_id_counterexample` |
