# Minimum Blocking Sets for Families of Partitions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guillermo Gamboa Quintero and Ida Kantor, *Minimum blocking sets for families of partitions* (`arXiv:2505.15362v2`, dated 2025-08-19; compiled LaTeX source `Spanning_Turan_250721.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2505_15362`.

## Formalization Notes

The notes below record discrepancies encountered when formalizing Guillermo Gamboa Quintero and Ida Kantor, *Minimum blocking sets for families of partitions* (`arXiv:2505.15362v2`, dated 2025-08-19; compiled source `Spanning_Turan_250721.tex`). Each item below identifies an omitted boundary assumption or typographical formula in the literal compiled statement, provides a compiling Lean 4 counterexample on the genuine mathematical objects satisfying all stated hypotheses, and points to the repaired formal statement proved in this repository.

### Summary of Statement Discrepancies

#### 1. Link-graph characterization of `3`-blocking sets (Theorem 3, lines 120–122)
- **Source statement**: "`\mathcal{E}` is a `3`-blocking set if and only if for each `X ⊆ V`, the graph `G_{\mathcal{E}}(X)` is connected."
- **Note**: The quantifier `for each X ⊆ V` omits `X ≠ ∅` (and, under the standard convention that connected graphs have a nonempty vertex set, `X ≠ V` so that `V \ X` is nonempty). The proof (lines 124–128) decomposes `V \ X` into nonempty parts `Y, Z` and treats `{X, Y, Z}` as a `3`-partition, implicitly requiring `X ≠ ∅` and `Y, Z ≠ ∅`. When `X = ∅`, `G_{\mathcal{E}}(∅)` has no edges regardless of `\mathcal{E}`, so `G_{\mathcal{E}}(∅)` is disconnected whenever `|V| ≥ 2`.
- **Lean counterexample**: `Papers.arxiv_2505_15362.characterization_counterexample_empty_set` (`Defs.lean`, lines 1114–1133), taking `V = Finset.univ : Finset (Fin 3)`, `E = {V}`, and `X = ∅ ⊆ V`: `E` is a `3`-blocking set on `V`, yet `linkGraph V E ∅` is edgeless on `3` vertices (`¬ Preconnected` and `¬ Connected`).
- **Amended formalization**: `isBlockingSet_three_iff_linkGraph_preconnected` adds `X.Nonempty` (covering `X = V` trivially by preconnectedness on the empty graph), and `isBlockingSet_three_iff_linkGraph_connected` adds `X.Nonempty` and `X ⊂ V` (`Defs.lean`, lines 998–1109).

#### 2. Component structure of `G_{\mathcal{H}(A,B)}(X)` (Lemma 4, lines 376–378)
- **Source statement**: "Let `X ⊆ A ∪ B` and suppose that `A` has some points that are in `X`, and `B` has some points that are not in `X`. Then `G_{\mathcal{H}(A,B)}(X)` is either connected or it has exactly two components. If `B ∩ X = ∅`, then `G_{\mathcal{H}(A,B)}(X)` is connected."
- **Note**: The hypotheses omit `A \ X ≠ ∅` (`A ∩ X ≠ A`), even though the proof at line 415 explicitly invokes `We know that A \ X ≠ ∅` and obtains a contradiction with `the assumption that A ∩ X ≠ A`. When `A ⊆ X` and `B ∩ X = ∅` (so `X = A`), every triple in `\mathcal{H}(A, B)` meets `A` twice and `B` once, so `G_{\mathcal{H}(A, B)}(A)` has vertex set `B` and zero edges, leaving `k` isolated components.
- **Lean counterexample**: `Papers.arxiv_2505_15362.bipHypergraph_counterexample_subset_left` (`BipartiteSubgraph.lean`, lines 1387–1414), with `k = 3`, disjoint `k`-element sets `A, B`, and `X = A`: all stated hypotheses (`X ⊆ A ∪ B`, `(A ∩ X).Nonempty`, `(B \ X).Nonempty`, `B ∩ X = ∅`) hold, yet `linkGraph (A ∪ B) (bipHypergraph a b) X` has `3` connected components and is disconnected.
- **Amended formalization**: `bipHypergraph_card_connectedComponent`, `bipHypergraph_connected_of_disjoint_right`, and `bipHypergraph_two_components_structure` include `(Finset.univ.map a \ X).Nonempty` (`BipartiteSubgraph.lean`).

#### 3. Blue adjacency to `\infty` when `n ≡ 1 (mod 3)` (Lemma 8, lines 515–518)
- **Source statement**: "For every `X ⊊ A_0 ∪ A_1 ∪ A_2`, there is a vertex `a ∈ (A_0 ∪ A_1 ∪ A_2) \ X` such that `{\infty, a}` is an edge of `G_{\mathcal{E}}(X)`."
- **Note**: The statement omits `X ≠ ∅`, whereas the proof at line 521 uses that some element of the circular sequence lies in `X`. If `X = ∅`, no triples of `\mathcal{E}` can contribute edges to `G_{\mathcal{E}}(∅)`.
- **Lean counterexample**: `Papers.arxiv_2505_15362.inftycon_counterexample_empty_set` (`ModZeroOne.lean`, lines 499–509), taking `n = 4` (`4 % 3 = 1`) and `X = ∅ ⊂ coreGround 4`, where `linkGraph (constrGround 4) (constrTriples 4) ∅` has no edge incident to `∞`.
- **Amended formalization**: `exists_adj_inftyVert_of_ssubset_coreGround` adds `X.Nonempty`, and `exists_adj_inftyVert` handles general `X ⊆ constrGround n` with `inftyVert h1 ∉ X`, `(coreGround n ∩ X).Nonempty`, and `¬ coreGround n ⊆ X` (`ModZeroOne.lean`).

#### 4. Blue adjacency to `\infty_1, \infty_2` when `n ≡ 2 (mod 3)` (Lemma 10, lines 568–574)
- **Source statement**: "Let `X ⊊ A_0 ∪ A_1 ∪ A_2`. If `\infty_1` (resp. `\infty_2`) is not adjacent to any point of `(A_0 ∪ A_1 ∪ A_2) \ X` in `G_{\mathcal{H}}(X)`, then `\infty_2` (resp. `\infty_1`) is adjacent to some point `a ∈ (A_0 ∪ A_1 ∪ A_2) \ X` and `{\infty_1, \infty_2}` is an edge of `G_{\mathcal{H}}(X)`."
- **Note**: As in Lemma 8, the statement omits `X ≠ ∅`, whereas the proof at line 577 finds an index `i_0` with `{u_{i_0}, v_{i_0}, w_{i_0}} ⊂ X` (respectively `{u_{i_0+1}, v_{i_0+2}, w_{i_0}} ⊂ X`). When `X = ∅`, `G_{\mathcal{E}}(∅)` has no edges at all.
- **Lean counterexample**: `Papers.arxiv_2505_15362.inftyonetwocon_counterexample_empty_set` (`ModTwo.lean`, lines 629–654), taking `n = 5` (`5 % 3 = 2`) and `X = ∅ ⊂ coreGround 5`, where neither `∞_1` nor `∞_2` is adjacent to any vertex of `coreGround 5 \ ∅` and `{∞_1, ∞_2}` is not an edge.
- **Amended formalization**: `inftyOne_inftyTwo_adj_of_ssubset_coreGround` adds `X.Nonempty`, and `inftyOne_inftyTwo_adj` handles general `X` with `∞_1 ∉ X`, `∞_2 ∉ X`, `(coreGround n ∩ X).Nonempty`, and `¬ coreGround n ⊆ X` (`ModTwo.lean`).

#### 5. Typographical formula for `\varphi_3(n)` in Section 5 (line 278)
- **Source display**: `\varphi_3(n) = ⌈n(n-1)/3⌉` (in the sentence motivation preceding the definition of `\gamma_3 = 1/3`).
- **Note**: The numerator factor `(n - 2)` from Theorem 1 (line 87) is miswritten as `(n - 1)`. At `n = 3`, `\varphi_3(3) = 1` whereas `⌈3(3-1)/3⌉ = 2`.
- **Lean counterexample**: `Papers.arxiv_2505_15362.minBlockingSize_three_formula_typo_counterexample` (`MainResults.lean`, lines 869–875).
- **Amended formalization**: `minBlockingSize_three_eq_ceil` and `minBlockingSize_three` prove the exact formula `\varphi_3(n) = ⌈n(n - 2)/3⌉ = (n(n - 2) + 2) / 3` (`MainResults.lean`), matching Theorem 1.

### Minor Typographical Notes (Without Effect on Theorem Statements)

The following typographical slips occur in prose or intermediate proof displays without affecting the validity of the theorems as formalized:

- **Definition 1 (line 69)**: `V = X_1 ∪ ... ∪ X_n` writes index `n` instead of `d`.
- **Section 2 small-`d` formulas (lines 108 and 110)**: `\varphi_1(n) = 1` and `\varphi_2(n) = n - 1` apply to `n ≥ 1` (since `\varphi_d(0) = 0` for `d ≥ 1`); `minBlockingSize_one` and `minBlockingSize_two` include `1 ≤ n`.
- **Proof of Theorem 5 (line 294)**: `\varphi_2(n) = n - 1 = \gamma_2 · n^1` uses equality where the theorem inequality `\varphi_2(n) ≤ \gamma_2 · n^1` (`n - 1 ≤ n`) is intended.
- **Proof of Theorem 6 (lines 337–338)**: The displayed recurrence factor writes `1 / 2^{d_0 - 1}` instead of `1 / (2^{d_0 - 1} - 1)`, writes `d` in place of `d_0` in three denominators/subscripts, and extends the summation upper limit in line 338 to `d_0` instead of `d_0 - 1`. `gammaConst_lt_point86_div_factorial` (`HighDimRecurrences.lean`) proves the inequality directly from the exact definition `\gamma_{d_0} = (2^{d_0 - 1} - 1)^{-1} ∑_{i=1}^{d_0 - 1} \gamma_{d_0 - i} / i!`.
- **Proof of Lemma 8 (line 521)**: The displayed circular sequence starts at `u_1, v_1, w_1, ...` rather than `u_0, v_0, w_0, ...`; indexing over all `ZMod k` (lines 157 and 521) handles all `3k` elements uniformly in `ModZeroOne.lean`.
- **Proof of Lemma 11 (line 613)**: "If `{\infty_1, \infty_2} = ∅`" stands for "If `{\infty_1, \infty_2} ∩ X = ∅`", as established in `ModTwo.lean`.

## Source & Attribution

- **Title**: *Minimum blocking sets for families of partitions*
- **Author(s)**: Guillermo Gamboa Quintero, Ida Kantor
- **Copyright**: Copyright © 2025 Guillermo Gamboa Quintero, Ida Kantor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15362v2 (`arXiv:2505.15362v2`, dated 2025-08-19; LaTeX source `Spanning_Turan_250721.tex`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Status

- **Axiom footprint**: Every theorem and lemma is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no unproved `sorry`s.
- **Compiled results formalized**: All 4 definitions, 11 lemmas, and 9 theorems in `Spanning_Turan_250721.tex` (plus the exact evaluations for `d = 1, 2`, the Turán complement duality, arch-connected hypergraph equivalence, the trivial star upper bound, and the `Θ(n ^ (d - 1))` remark) are formalized faithfully on canonical `Mathlib` and `TauCeti` types (`Finpartition`, `SimpleGraph`, `TauCeti.UniformHypergraph`, `Asymptotics.IsLittleO`, `ZMod`, `Filter.Tendsto`).
- **Open problems (Section 11)**:
  - *Problem 1* (improving the constants `c₁`, `c₂` in `c₁ n^{d-1} ≤ φ_d(n) ≤ c₂ n^{d-1}`) is an open research question with no claim in the source paper.
  - *Problem 2* (whether `lim_{n → ∞} φ_d(n) / n^{d-1}` exists for fixed `d`) is stated as the proposition `ExistsAsymptoticConstant d` and proved unconditionally for `d = 1, 2, 3` (`existsAsymptoticConstant_one`, `existsAsymptoticConstant_two`, `existsAsymptoticConstant_three`); its truth for `d ≥ 4` remains open.
- **Discrepancies repaired**: Minor missing-nonemptiness hypotheses in four link-graph statements and a formula typo in Section 5 are documented with explicit compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Module | Contents & Main Results |
|:--- |:--- |
| [Papers/arxiv_2505_15362.lean](Papers/arxiv_2505_15362/) | Umbrella module re-exporting all seven submodules |
| [Defs.lean](Papers/arxiv_2505_15362/Defs.lean) | `IsDPartition` (`Finpartition` equivalence), `BlocksPartition`, `IsBlockingSet`, `IsArchConnected` (`TauCeti.UniformHypergraph` equivalence), `completePartiteEdges` (Turán duality), `minBlockingSize` (`φ_d(n)`), `minBlockingSize_one`, `minBlockingSize_two`, `linkGraph` (`G_E(X)`), `isBlockingSet_three_iff_linkGraph_{preconnected,connected}` (Theorem 3), `ceil_le_minBlockingSize_three`, and `characterization_counterexample_empty_set` |
| [BipartiteSubgraph.lean](Papers/arxiv_2505_15362/BipartiteSubgraph.lean) | `circularSegment`, `bipHypergraph` (`H(A, B)`), `card_bipHypergraph`, `bipHypergraph_induce_left_connected` (Lemma 3), `bipHypergraph_card_connectedComponent`, `bipHypergraph_connected_of_disjoint_right`, `bipHypergraph_two_components_structure` (Lemma 4), and `bipHypergraph_counterexample_subset_left` |
| [HighDimRecurrences.lean](Papers/arxiv_2505_15362/HighDimRecurrences.lean) | `linkHypergraph` (`L_E(X)`), `lower_bound_minBlockingSize{_rat}` (Theorem 4), `asymptotic_lower_bound_minBlockingSize`, `starBlockingSet`, `minBlockingSize_le_pred_choose`, `asymptotic_upper_bound_minBlockingSize_trivial`, `minBlockingSize_two_mul` (Lemma 1), `minBlockingSize_le_add_pred{_of_lt}` (Lemma 2), `gammaConst` (`γ_d`), `gammaConst_le_inv_factorial`, and `gammaConst_lt_point86_div_factorial` (Theorem 6) |
| [RedSubgraph.lean](Papers/arxiv_2505_15362/RedSubgraph.lean) | `ConstrVert`, `constrGround`, `partSet` (`A_0, A_1, A_2`), `redTriples`, `blueTriples`, `constrTriples`, `card_constrTriples_eq_ceil`, `redGraph`, `redGraph_connected_of_none_subset` (Lemma 5), `redGraph_connected_of_two_or_one_subset` (Lemma 6), and `coreGround_subset_dichotomy` |
| [ModZeroOne.lean](Papers/arxiv_2505_15362/ModZeroOne.lean) | `linkGraph_constrTriples_connected_of_mod_eq_zero_aux` (Lemma 7), `isBlockingSet_constrTriples_of_mod_eq_zero` (Theorem 7), `exists_adj_inftyVert{_of_ssubset_coreGround}` (Lemma 8), `inftycon_counterexample_empty_set`, `linkGraph_constrTriples_connected_of_mod_eq_one_aux` (Lemma 9), and `isBlockingSet_constrTriples_of_mod_eq_one` (Theorem 8) |
| [ModTwo.lean](Papers/arxiv_2505_15362/ModTwo.lean) | `inftyOne_inftyTwo_adj{_of_ssubset_coreGround}` (Lemma 10), `inftyonetwocon_counterexample_empty_set`, `linkGraph_constrTriples_connected_of_mod_eq_two_aux` (Lemma 11), `isBlockingSet_constrTriples_of_mod_eq_two` (Theorem 9), and `minBlockingSize_three{_eq_ceil}_of_mod_eq_two` |
| [MainResults.lean](Papers/arxiv_2505_15362/MainResults.lean) | `minBlockingSize_three_eq_ceil` & `minBlockingSize_three` (Theorem 1), `minBlockingSize_le_gammaConst_mul_pow_add` (Theorem 5), `asymptotic_upper_bound_minBlockingSize_gammaConst`, `minBlockingSize_asymptotic_bounds` (Theorem 2), `minBlockingSize_eventually_lt_pred_choose`, `exists_pos_order_of_magnitude_bounds`, `ExistsAsymptoticConstant` (Section 11 Problem 2) for `d = 1, 2, 3`, `minBlockingSize_three_formula_typo_counterexample`, and `blockingSet_nonvacuous_small_cases` |
