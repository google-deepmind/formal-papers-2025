# Orbit Sets, Transitivity, and Sensitivity with Upper Semicontinuous Maps (`arXiv:2507.12272`)

Lean 4 formalization of all definitions, lemmas, propositions, theorems, corollaries, and counterexamples in:

> Jeison Amorocho, Javier Camargo, and Sergio Macías,
> *Orbit sets, transitivity, and sensitivity with upper semicontinuous maps*,
> `arXiv:2507.12272` (2025).

## Source & Attribution

- **Title**: *Orbit sets, transitivity, and sensitivity with upper semicontinuous maps*
- **Author(s)**: Jeison Amorocho, Javier Camargo, Sergio Macías
- **Copyright**: Copyright © 2025 Jeison Amorocho, Javier Camargo, Sergio Macías (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.12272 (`arXiv:2507.12272`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- Every theorem, proposition, lemma, corollary, remark, and example in Sections 2–6 of `main.tex` (lines 1–1299, up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2507_12272` across the modules in `Papers/arxiv_2507_12272/` with zero `sorry`s.
- Open research questions stated in the paper (`Question 3.18`, `Question 4.1`, `Problem 4.6`) are noted as open problems rather than theorems.
- **Source Discrepancies**: In Section 2 (`main.tex:168--176`), `[MS, Theorem 2.1.27]` is recalled for a general compactum $X$ without assuming $X$ is connected; see [Formalization Notes](#formalization-notes) for the formalized counterexample `Papers.arxiv_2507_12272.exists_compactum_not_isContinuum_jonesT_singleton` on $\{0, 1\}^{\mathbb{N}}$ and the sharp continuum-hypothesis theorems `Papers.arxiv_2507_12272.isContinuum_jonesT_of_isContinuum` and `Papers.arxiv_2507_12272.isContinuum_jonesT_singleton`.

## Module Map

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2507_12272/Defs.lean) | Sections 2, 3, 5, 6 | Jones' set function `jonesT`, continuum notions (`IsDendrite`, `IsAposyndetic`, `IsJonesTIdempotentOnClosed`), set-valued iteration (`setImage`, `setMapComp`, `setMapIter`), `orbitSet`, `orbitSetTrunc`, `IsVietorisContinuous`, transitivity/dense-orbit/minimality predicates, and sensitivity predicates. |
| [`Semicontinuity.lean`](Papers/arxiv_2507_12272/Semicontinuity.lean) | Section 2 (`\label{propB}`, `\label{defT}`), Section 3 (`\label{lem0}`–Corollary 3.10) | Single-valued transitivity vs. dense orbits (`isSingleTransitive_iff_exists_hasSingleDenseOrbit`), coordinate projections of orbit sets (`image_eval_orbitSet_eq_setMapIter`), Vietoris/topological-limit/graph characterizations (`tfae_lowerHemicontinuous`, `tfae_upperHemicontinuous`), continuity in Vietoris topology (`isVietorisContinuous_iff_continuous`), continuum preservation and disconnected counterexample for $\mathcal{T}$ (`isContinuum_jonesT_of_isContinuum`, `exists_compactum_not_isContinuum_jonesT_singleton`), upper semicontinuity of $x \mapsto \mathcal{T}(\{x\})$, and composition/iteration preservation theorems. |
| [`OrbitSets.lean`](Papers/arxiv_2507_12272/OrbitSets.lean) | Section 3 (`\label{theo87g5}`–Example 3.17) | Closedness, compactness, and nonemptiness of `orbitSet` and `⋃ x, orbitSet F x` (`isClosed_orbitSet`, `isCompact_orbitSet`, `isCompact_iUnion_orbitSet`), non-upper-semicontinuous counterexamples, finite truncations (`orbitSetTrunc`), connectedness (`isContinuum_orbitSet`), Cantor orbit set theorem (`nonempty_orbitSet_homeomorph_cantorSet`), reflection correspondence $F(t) = \{t, 1 - t\}$, and the devil's staircase example. |
| [`ContinuumOrbits.lean`](Papers/arxiv_2507_12272/ContinuumOrbits.lean) | Section 4 (Example 4.2–Proposition 4.3) | Realizations of convergent sequences, Cantor space, compacta with closed copies, and `[0, 1]` as orbit sets (`nonempty_orbitSet_ex42OneMap_homeomorph`, `nonempty_orbitSet_ex42TwoMap_homeomorph`, `nonempty_orbitSet_ex42ThreeMap_homeomorph`, `nonempty_orbitSet_ex42FourMap_homeomorph`), and the infinite-dimensional continuum embedding `[0, 1]^ℕ` (`isContinuum_orbitSet_infDimOrbitMap`, `isEmbedding_infDimOrbitEmbed`). |
| [`DendriteOrbits.lean`](Papers/arxiv_2507_12272/DendriteOrbits.lean) | Section 4 (Example 4.4, Figure 2) | Realization of the infinite fan dendrite $F_\omega$ as $\mathcal{O}_F(0)$ (`isDendrite_orbitSet_fanDendriteMap_zero`) and homeomorphism with the planar union of segments (`nonempty_orbitSet_fanDendriteMap_homeomorph_planarFan`). |
| [`GehmanDendrite.lean`](Papers/arxiv_2507_12272/GehmanDendrite.lean) | Section 4 (Example 4.5, Figure 3) | Realization of the Gehman dendrite as $\mathcal{O}_F(0)$, dyadic arc decomposition, diameter bounds, and dendrite proof (`isDendrite_orbitSet_gehmanDendriteMap_zero`). |
| [`HarmonicFan.lean`](Papers/arxiv_2507_12272/HarmonicFan.lean) | Section 4 (Example 4.8) | Construction of the harmonic fan $X = \bigcup_{i=0}^\infty \overline{oa_i} \subseteq \mathbb{R}^2$ and explicit evaluation of $\mathcal{T}(\{z\})$ (`jonesT_singleton_harmonicFan`). |
| [`JonesSetFunction.lean`](Papers/arxiv_2507_12272/JonesSetFunction.lean) | Section 4 (Aposyndetic remark–Example 4.9) | Orbit sets of $T(x) = \mathcal{T}(\{x\})$ for aposyndetic continua (`orbitSet_jonesT_of_isAposyndetic`), indecomposable continua (Remark 4.7, `nonempty_orbitSet_jonesT_homeomorph_of_isIndecomposable`), the harmonic fan with $\mathcal{O}_T(o) \cong [0, 1]^{\mathbb{N}}$ via Keller's theorem (Example 4.8, `nonempty_orbitSet_jonesT_harmonicFanOrigin_homeomorph`), and decomposable homogeneous continua (Example 4.9, `isContinuum_orbitSet_jonesT`). |
| [`InverseLimitOrbits.lean`](Papers/arxiv_2507_12272/InverseLimitOrbits.lean) | Section 4 (Theorem 4.10–Corollary 4.12) | Union of orbit sets of $F(x) = \bigcup_{i=1}^k f_i^{-1}(x)$ as sequential inverse limits (`iUnion_orbitSet_preimageUnionMap_eq`), connectedness under a common fiber point (`isContinuum_iUnion_orbitSet_preimageUnionMap`), and coincidence/continuum corollary on arc-like continua (`isContinuum_iUnion_orbitSet_two_preimages`). |
| [`Transitivity.lean`](Papers/arxiv_2507_12272/Transitivity.lean) | Section 5 (`\label{proptgf6r}`, Remark 5.2, Theorem 5.5–Corollary 5.6) | Implications among dense orbits, transitivity, and weak dense orbits (`isSetTransitive_of_exists_hasSetDenseOrbit`, `exists_hasSetWeakDenseOrbit_of_isSetTransitive`), upper-semicontinuous separating counterexample (Remark 5.2), equivalence of dense minimality and weak dense minimality (`isSetDenseMinimal_iff_isSetWeakDenseMinimal`), and transitivity corollary (`isSetTransitive_of_isSetWeakDenseMinimal`). |
| [`ProngTransitivity.lean`](Papers/arxiv_2507_12272/ProngTransitivity.lean) | Section 5 (Example 5.3) | Continuous correspondence `prongMap` on the three-prong continuum $(\{0, 1, 2\} \times [0, 1]) \cup ([0, 2] \times \{0\})$ with a weak dense orbit (`hasSetWeakDenseOrbit_prongMap_of_fst_eq_two`) that is not transitive (`not_isSetTransitive_prongMap`). |
| [`TwoSlopeTransitivity.lean`](Papers/arxiv_2507_12272/TwoSlopeTransitivity.lean) | Section 5 (Example 5.4, Figure 4) | Upper semicontinuous correspondence `transNoWeakDenseF` derived from the two-slope piecewise-linear interval map that is set-transitive yet admits no point with a weak dense orbit (`exists_upperHemicontinuous_isSetTransitive_no_weakDenseOrbit`). |
| [`Sensitivity.lean`](Papers/arxiv_2507_12272/Sensitivity.lean) | Section 6 (`\label{prop8uy61}`–Example 6.5) | Sensitivity implication hierarchy (`isSetSensitive_of_isStronglySensitive`, `isWeaklySensitive_of_isSetSensitive`, `isWeaklySensitive_of_isDevaneySensitive`, `isSetSensitive_of_isLiYorkeSensitive`), constant-map remark (`isWeaklySensitive_and_not_isSetSensitive_constUnivMap`), and tent-map counterexamples separating strong, Hausdorff set-, weak, and Li–Yorke sensitivity (Examples 6.3 and 6.5). |

## Formalization Notes

1. **Connectedness hypothesis omitted in the recall of `[MS, Theorem 2.1.27]` (`main.tex:168--176`, `arXiv:2507.12272`)**:
   - **Original statement**: Section 2 begins "Given a compactum $X$, we define Professor Jones' Set Function $\mathcal{T}$ as follows..." and then states: "Note that if $W$ is a subcontinuum of $X$, then $\mathcal{T}(W)$ is a subcontinuum of $X$ [MS, Theorem 2.1.27]. Hence, $\mathcal{T}(\{x\})$ is a subcontinuum of $X$ for each $x \in X$."
   - **Issue**: Without assuming that the ambient compactum $X$ is connected (i.e., a continuum, as required in Macías, *Set Function $\mathcal{T}$: An Account on F. B. Jones' Contributions to Topology*, Theorem 2.1.27), $\mathcal{T}(W)$ and $\mathcal{T}(\{x\})$ need not be connected. On the Cantor compactum $X = \{0, 1\}^{\mathbb{N}}$, every subcontinuum $W \subseteq X$ is a singleton with empty interior, so $\mathcal{T}(\{x\}) = X$ is disconnected.
   - **Formalized counterexample & sharp repair**:
     - Counterexample (proved under standard Lean axioms in [`Papers/arxiv_2507_12272/Semicontinuity.lean`](Papers/arxiv_2507_12272/Semicontinuity.lean)): `Papers.arxiv_2507_12272.exists_compactum_not_isContinuum_jonesT_singleton`.
     - Repaired theorems (requiring `[ConnectedSpace X]` so that $X$ is a Hausdorff continuum): `Papers.arxiv_2507_12272.isContinuum_jonesT_of_isContinuum` and `Papers.arxiv_2507_12272.isContinuum_jonesT_singleton`.
