# On certain blocking sets and the minimum weight of the code of generalised polygons (`arXiv:2511.07697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On certain blocking sets and the minimum weight of the code of generalised polygons*
- **Author(s)**: Sebastian Petit, Geertrui Van de Voorde
- **Copyright**: Copyright © 2025 Sebastian Petit, Geertrui Van de Voorde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07697 (`arXiv:2511.07697v1`, submitted 2025-11-10); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Formalized version**: `main.tex` (`arXiv:2511.07697v1`).
- **Main theorem scope**:
  - `main_polygonCode_minWeight` proves the complete Theorem `\label{main}` unconditionally under the exact hypotheses of `main.tex` (lines 808–816): minimum Hamming distance `s + 1`, every weight-`(s + 1)` codeword supported on a distance `d`-trace `T_{d,x,y}` with `1 ≤ d ≤ m - 1` and `s < t → Odd d`, and the scalar-multiple-of-a-line characterization for `m = 2` with `s < t`.
  - The top-level trace case `d = m` is excluded unconditionally across all gonality values and all fields `F` satisfying `altGeomSum F s k ≠ 0` (`1 ≤ k ≤ m - 1`): for `m = 2` via `contradict_m_eq_two_uncond` (using ball variance and a dual indicator `𝔦_U - 𝔦_T`), for `m = 3` via `contradict_m_eq_three_uncond` (combining weighted-vector pairings when `(s : F) ≠ 0` with distance-`4` ball variance and a dual indicator `𝔦_A + 𝔦_{S₂} - 𝔦_U` when `(s : F) = 0`), for `m = 4` via `feitHigman_weak`, and for `m ≥ 5` via `higman_haemersRoos_thick`.
- **Concrete non-vacuity witnesses**:
  - `W(2)` (`SymplecticTwoPoint`, `SymplecticTwoLine`, order `(2, 2)`) over `ZMod 2` and `ZMod 3` (`isRegularPolygon_symplecticTwo`, `exists_isProjectivePoint_symplecticTwo`, `nonvacuity_weightedVectors_symplecticTwo`, `nonvacuity_main_symplecticTwo_zmod2`, `nonvacuity_main_symplecticTwo_zmod3`).
  - `Q^-(5, 2)` (`EllipticFivePoint`, `EllipticFiveLine`, order `(2, 4)` with `s < t`, constructed in `EllipticFiveWitness.lean`) over `ZMod 2` and `ZMod 3` (`nonvacuity_main_ellipticFive_zmod2`, `nonvacuity_main_ellipticFive_zmod3`).

## Formalization Notes

All entries below refer strictly to `main.tex` (`arXiv:2511.07697v1`, submitted 2025-11-10). Each minor discrepancy has an explicit Lean repair, downstream proofs, and (for omitted-hypothesis items) a compiling counterexample inside `Papers.arxiv_2511_07697` under standard Lean axioms.

1. **Lemma `\label{smallcx}` (`main.tex:752–760`, `arXiv:2511.07697v1`): omitted `c ≠ 0` hypothesis.**
   - *Observation*: The statement quantifies over an arbitrary `c ∈ F𝒫` without requiring `c ≠ 0` (`c.support.Nonempty`), whereas `main.tex:758` begins by picking a point `w ∈ supp(c)` (and `main.tex:759` writes `\cx(w)` for `\cv(w)`).
   - *Counterexample*: On `W(2)` (`s = t = 2`, `m = 2`) over `F = ZMod 2`, `c := 0` satisfies both the covering hypothesis (every line `l` is covered by `𝔠_v` for any `v ∈ l`, as `1 - 2 = 1 ≠ 0` in `ZMod 2`) and `⟨0, 𝔠_v · 𝔦_l⟩ = 0`, yet `|supp(0)| = 0 ≤ t + 1` (`Papers.arxiv_2511_07697.not_smallcx_zero_symplecticTwo` in `WeightedVectors.lean`).
   - *Repair*: `Papers.arxiv_2511_07697.add_one_lt_ncard_support_of_covered` (`WeightedVectors.lean`) includes `(hc_ne : c ≠ 0)`, and all downstream results (`main_polygonCode_minWeight`) hold cleanly.

2. **Perp-geometry definition (`main.tex:626–635`, `arXiv:2511.07697v1`, Section 2.4): punctured `𝒫₂(x)` vs. `𝒫_{≤ 2}(x)`.**
   - *Observation*: `main.tex:629` writes `𝒫' = 𝒫₂(x)` rather than `𝒫_{≤ 2}(x) = {x} ∪ 𝒫₂(x)` (`x^⊥`, matching Remark `\ref{remark:W3q}`), omitting `x` itself. Any two distinct lines in `ℒ₁(x)` are then disjoint inside `𝒫₂(x)`, so no point in any weak generalised `2m`-gon satisfies the projective-plane axioms on `(𝒫₂(x), ℒ')`.
   - *Disproof and witness*: `Papers.arxiv_2511_07697.not_isPuncturedProjectivePoint` (`DistanceTraces.lean`) proves `¬ IsPuncturedProjectivePoint P L m x` universally for every weak generalised `2m`-gon `(P, L)` and point `x : P`. Using `PerpPoint P L x` (`𝒫_{≤ 2}(x)`) repairs the definition (`isXBlockingSet_distTrace_two_of_isProjectivePoint`), witnessed non-vacuously by the Fano perp-geometry at `0` on `W(2)` (`exists_isProjectivePoint_symplecticTwo`).

3. **Lemma `\label{traceLines}` (`main.tex:519–531`, `arXiv:2511.07697v1`) and Theorem `\label{distanceTraces}` (`main.tex:600–603`).**
   - *Observation*: Lemma `\label{traceLines}` omits `|C| = s + 1`, though `main.tex:546` invokes Lemma `\label{exists0}` which assumes `|C| = s + 1`.
   - *Counterexample*: On `W(2)` (`s = t = 2`, `m = 2`), for a point `p` and incident line `l₀`, the `12`-point complement `C := {q | q ∉ l₀}` is an `𝒳`-blocking set satisfying `|(𝒫₂(p) ∩ C)| ≥ 2` and `𝒫_{≤ 1}(p) ∩ C = ∅`, yet `C ∩ 𝒫₁(l₀) = ∅` for `l₀ ∈ Γ₁(p)` (`Papers.arxiv_2511_07697.not_traceLines_without_card_symplecticTwo` in `DistanceTraces.lean`).
   - *Repair*: `Papers.arxiv_2511_07697.isFamilyBlockingSet_pointSphere_sub_one` adds `C.ncard = s + 1`. Furthermore, the proof of Theorem `\label{distanceTraces}` (`main.tex:600–603`) concludes `C = T_{d,x,y}` from `C ⊆ T_{d,x,y}` without noting `|T_{d,x,y}| ≤ s + 1 = |C|` or the `d = 1` boundary case (`2m - 1 > 2m - 2`); `distanceTraces_of_isXBlockingSet` proves both steps explicitly (`ncard_distTrace_le_gammaSphere_one` and direct handling of `d = 1`).

4. **Lemmas `\label{smallC1}` and `\label{smallC}` (`main.tex:464–491`, `arXiv:2511.07697v1`): ordinary `2m`-gon case `s = t = 1`.**
   - *Note*: `main.tex:466, 472, 490` write the closed-form quotient `(s^m t^m - 1)/(s t - 1)`, whose denominator vanishes for ordinary `2m`-gons (`s = t = 1`). `BlockingSets.lean` states `geomSum_le_ncard_of_blocks_lines` and `add_one_le_ncard_of_isXBlockingSet` using the equivalent geometric sum `∑ i ∈ Finset.range m, (s * t) ^ i` (evaluating to `m ≥ 2 = s + 1` at `s = t = 1`), and also records `pow_sub_one_div_le_ncard_of_blocks_lines`.

5. **Proof details in `\label{starLemma}` and `\label{main}` (`main.tex:425, 837`).**
   - In `\label{starLemma}`(i) (`main.tex:425`), the inductive hypothesis gives `M ∈ ℒ_{≤ 2k - 2}(L)` (not `ℒ_{2k - 2}(L)`), yielding `N₁ ∈ ℒ_{≤ 2k}(L)` as stated in the lemma (`exists_line_inter_pointBall_eq_inter_line`).
   - In `\label{main}` (`main.tex:837`), `main.tex` invokes Theorem `\label{distanceTraces}` (`1 ≤ d ≤ m`) and leaves `d = m` unaddressed beyond `m = 2` with `s < t`; `main_polygonCode_minWeight` establishes `1 ≤ d ≤ m - 1` unconditionally across all `m ≥ 2`.

## Module & Theorem Map

All declarations live inside `namespace Papers.arxiv_2511_07697` and are built on canonical upstream carriers (`Configuration.*`, `ℙ K V`, `TauCeti.LinearCode`, `Submodule.euclideanDual`, `Set.hammingMinDist`).

| Module | Contents & Source Mapping (`main.tex`, `arXiv:2511.07697v1`) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Core polygon, metric, blocking, trace, perp, embedding, and code definitions (L86–319, L445–750) | `IsWeakGeneralizedPolygon`, `IsThickGeneralizedPolygon`, `pointSphere`, `pointBall`, `IsXBlockingSet`, `distTrace`, `IsDistTrace`, `PerpPoint`, `PerpLine`, `IsRegularPolygon`, `FullEmbedding`, `polygonCode`, `altGeomSum`, `weightedPointVec`, `IsCoveredBy` |
| `LeviEquivalences.lean` | Section 1.2.1 equivalences | `hasOrdinaryPolygon_succ_iff_three_le`, `isWeakGeneralizedPolygon_iff_leviGraph`, `isThickGeneralizedPolygon_iff_isGeneralizedPolygon`, `existsUnique_closest_point`, `support_weightedPointVec_eq` |
| `BlockingSets.lean` | Section 2.1–2.2 | `gammaBall_inter_gammaBall_eq`, `exists_line_inter_pointBall_eq_inter_line`, `exists_point_inter_pointBall_eq_inter_line`, `ncard_inter_pointBall_eq_one_or`, `line_isXBlockingSet`, `geomSum_le_ncard_of_blocks_lines`, `add_one_le_ncard_of_isXBlockingSet` |
| `DistanceTraces.lean` | Section 2.3–2.4 (`\label{exists0}`, perp-geometry) | `exists_adj_disjoint_pointBall_of_card`, `isFamilyBlockingSet_pointSphere_sub_one`, `not_traceLines_without_card_symplecticTwo`, `subset_pointSphere_of_blocking_sub_one`, `distanceTraces_of_isXBlockingSet`, `isXBlockingSet_distTrace_two_of_isProjectivePoint`, `not_isPuncturedProjectivePoint`, `exists_isProjectivePoint_symplecticTwo` |
| `BagchiSastryDual.lean` | Section 1.2.2 dual code bound (`\label{BS}`(i)) | `setIndicator_sub_bipartition_dual_mem`, `bagchiSastry_dual_minDist` |
| `BagchiSastry.lean` | Section 1.2.2 primal code bound (`\label{BS}`(ii)) | `bagchiSastry_primal_minDist` |
| `ClassicalCodes.lean` | Section 1.2.3–1.2.4 classical code bounds | `boseBurton_equality_iff`, `assmusKey_projectivePlane`, `assmusKey_projectiveSpace`, `minDist_polygonCode_of_fullEmbedding` |
| `RegularityWitness.lean` | Section 1.2.2 regularity witness on `W(2)` (`main.tex` lines 222–224) | `isRegularPolygon_symplecticTwo` |
| `WeakPolygonOrder.lean` | Weak polygon finiteness, `s = t = 1` ordinary `n`-gon characterization, and odd-gonality `s = t` | `weak_finite_points`, `weak_finite_lines`, `isOrdinaryPolygonSubgeometry_univ_of_order_one_one`, `order_eq_of_odd_gonality` |
| `FeitHigmanOdd.lean` | Odd-gonality reduction and Chebyshev / Christoffel–Darboux spectral machinery for Theorem 1 (`main.tex` L139–149) | `chebU`, `feitHigman_odd` |
| `SubdividedReduction.lean` | Weak-to-thick order-`(1, t)` subdivision reduction for Theorem 1 | `even_gonality_of_order_one_lt`, `exists_halved_generalizedPolygon` |
| `FeitHigmanEven.lean` | Bose–Mesner distance recurrence, Christoffel–Darboux projections, Niven rationality, and quadrangle divisibility (`main.tex` L139–149) | `evenPolyP`, `aeval_evenPolyP`, `evenCDPoly`, `niven_thick_even`, `dvd_of_quadrangle_order` |
| `ParameterBounds.lean` | Krein/Hadamard positivity bounds, Theorem 1 (Feit–Higman, L139–149), and Theorem 2 (Higman / Haemers–Roos, L151–159) | `feitHigman_weak`, `higman_haemersRoos_thick` |
| `WeightedVectors.lean` | Section 3.1 weighted-vector lemmas (`\label{cx1}`–`\label{neverEmpty}`) | `weightedPointVec_dotProduct_lineIndicator`, `weightedPointVec_sub_mem_euclideanDual`, `dotProduct_weightedPointVec_eq`, `exists_point_dotProduct_weightedPointVec_eq_zero`, `add_one_lt_ncard_support_of_covered`, `not_smallcx_zero_symplecticTwo`, `exists_point_mul_weightedPointVec_eq_mul_lineIndicator`, `exists_point_dotProduct_mul_lineIndicator_eq`, `dotProduct_weightedPointVec_ne_zero`, `isXBlockingSet_support_of_minWeight` |
| `TraceExclusions.lean` | Ball variance identity, metric trace helpers, and unconditional `d = m = 2` exclusion | `sum_variance_pointBall`, `ncard_pointSphere_two`, `contradict_m_eq_two_uncond` |
| `HexagonMetricCounts.lean` | Distance-`4` ball and opposite-pair intersection counts in weak generalised hexagons (`m = 3`) | `edist_inl_eq_six_of_walks`, `walks_disjoint_of_distTrace_three`, `ncard_pointBall_four`, `ncard_pointBall_four_inter_of_edist_six` |
| `TraceExclusionsThree.lean` | Unconditional exclusion of `d = m = 3` in Theorem `\label{main}` | `contradict_m_eq_three_of_ne_zero`, `contradict_m_eq_three_of_zero`, `contradict_m_eq_three_uncond` |
| `EllipticFiveWitness.lean` | `Q^-(5, 2)` (`s = 2 < t = 4`, 27 points, 45 lines) construction | `EllipticFivePoint`, `EllipticFiveLine`, `isGeneralizedQuadrangle_ellipticFive`, `isThickGeneralizedPolygon_ellipticFive`, `hasPolygonOrder_ellipticFive` |
| `PolygonCodes.lean` | Section 3.2 main theorems (`\label{main}`, L806–849) | `polygonCode_minDist`, `main_polygonCode_minWeight` |
| `NonVacuityWitness.lean` | Joint intended-domain `W(2)`, `Q^-(5, 2)`, and `PG(2, 2)` witnesses over `ZMod 2` and `ZMod 3` | `nonvacuity_main_symplecticTwo_zmod2`, `nonvacuity_main_symplecticTwo_zmod3`, `nonvacuity_main_ellipticFive_zmod2`, `nonvacuity_main_ellipticFive_zmod3`, `nonvacuity_fullEmbedding_ellipticFive`, `nonvacuity_bagchiSastryAndClassical_witnesses` |

## Verification

Built and checked against the umbrella target `'Papers.arxiv_2511_07697'` via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2511_07697'`
