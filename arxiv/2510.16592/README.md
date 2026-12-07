# Hypercube Edge Slicing Lower Bound (`arXiv:2510.16592`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of Lisa Sauermann and Zixuan Xu, *Improved lower bound for hypercube edge slicing* (`arXiv:2510.16592v1`, submitted 2025-10-18, updated 2025-10-21).

## Formalization Notes

Compiled source: Lisa Sauermann and Zixuan Xu, *Improved lower bound for hypercube edge slicing*, `arXiv:2510.16592v1` (submitted 2025-10-18, updated 2025-10-21), `main.tex` and `appendix.tex`.

### 1. Boundary Hypothesis `2 ≤ n` in Matrix Decomposition (Proposition 4.1)

- **Source location**: `main.tex`, Section 4, Proposition 4.1 (and `appendix.tex`, Appendix B).
- **Note**: Proposition 4.1 is stated for an arbitrary real $k \times n$ matrix $A$ with all entries nonzero, without explicitly specifying $n \ge 2$ (as reflected in the proof in `appendix.tex`, where the potential bound divides by $W^2 = 10^8 k (\log n) / n$).
- **Counterexample at $n = 1$**: Take $k = 1$, $n = 1$, and $A = [[1]]$ (every entry is nonzero). The partition bound $|N_2| \le n / 2 = 1 / 2$ forces $N_2 = \varnothing$ and $N_1 = \{0\}$. Since $\log 1 = 0$, condition (2) requires $\sqrt{\sum_{i \in K_1} (A'_{i0})^2} \le 0$. If $0 \in K_1$, this forces $A'_{00} = 0$, contradicting condition (1) ($|A'_{00}| = 1$). Hence $0 \in K_2$; however, condition (3) (combined with Definition 3.2, which requires a positive integer number of disjoint blocks of size at least $100$) cannot hold on $N_2 = \varnothing$.
- **Lean counterexample**: `Papers.arxiv_2510_16592.not_matrix_decomp_fin_one` in `Papers/arxiv_2510_16592/MatrixDecomposition.lean` verifies all standing assumptions at $k = 1$, $n = 1$, $A = [[1]]$ and proves the negation of the decomposition conclusion.
- **Amended formalization**: `Papers.arxiv_2510_16592.exists_matrix_decomposition_with_scales` and `Papers.arxiv_2510_16592.exists_matrix_decomposition_containsScales` include the explicit hypothesis `2 ≤ n` (which holds with wide margin in the main theorem, where $n \ge 2 \cdot 10^8$).

## Source & Attribution

- **Title**: *Improved lower bound for hypercube edge slicing*
- **Author(s)**: Lisa Sauermann, Zixuan Xu
- **Copyright**: Copyright © 2025 Lisa Sauermann, Zixuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16592 (`arXiv:2510.16592v1`, submitted 2025-10-18, updated 2025-10-21); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes the complete compiled preprint (`main.tex` and `appendix.tex`, `arXiv:2510.16592v1`, submitted 2025-10-18, updated 2025-10-21): the edge-slicing geometry on both $\{\pm 1\}^n$ and $\{0, 1\}^n$, hyperplane coefficient perturbation ("wiggling"), probabilistic preliminaries (Chernoff–Hoeffding, biased Erdős–Littlewood–Offord, many-scale anti-concentration, and continuous Littlewood–Offord via Bobkov–Chistyakov log-concave anti-concentration), the Yehuda–Yehudayoff row-rescaling matrix decomposition (Proposition 4.1, with the explicit `2 ≤ n` hypothesis noted in `## Formalization Notes`), the two-stage random vector construction `X = X₀ + X₁`, and the main theorem (Theorem 1.1) showing that every hyperplane collection slicing all edges of the $n$-dimensional hypercube has cardinality strictly exceeding $n^{13/19} / (10^{11} \log^{32/19} n)$ for all $n \ge 2 \cdot 10^8$.

## Module Architecture

- `Papers.arxiv_2510_16592` (`Papers/arxiv_2510_16592.lean`): root umbrella re-exporting all modules below.
- `PaperLib.Probability.AntiConcentration.LogConcave`: Bobkov–Chistyakov supremum–variance bound and interval/small-ball anti-concentration for 1D log-concave densities and independent sums of uniform-interval random variables.
- `Papers/arxiv_2510_16592/MatrixDecomposition.lean`: row rescaling `IsRowRescaling`, greedy renormalization matrix decomposition for `2 ≤ n`, and `not_matrix_decomp_fin_one` witnessing `n = 1`.
- `Papers/arxiv_2510_16592/Preliminaries.lean`: biased product measure `muP`, `ContainsScales`, scale magnitude interval bound, block-flip anti-concentration for vectors with many scales, Chernoff–Hoeffding inequality, and biased Erdős–Littlewood–Offord theorem.
- `Papers/arxiv_2510_16592/ContinuousLittlewoodOfford.lean`: continuous Littlewood–Offord lemma for independent `U[aᵢ, bᵢ]` sums, `U[-1, 1]` product measures `prodUnifMeasure`, and two-variable conditioning estimates.
- `Papers/arxiv_2510_16592/HyperplaneWiggle.lean`: Euclidean $\{\pm 1\}^n$ edge-slicing geometry (`SignSlicesAllEdges`), affine equivalence `boolToSignAffineEquiv` with `{0, 1}^n` (`BooleanCube.SlicesAllEdges`), hyperplane perturbation (`exists_nonzero_coeff_bangSign_of_signSlicesAllEdges`), and small-dimension/mid-hyperplane witnesses.
- `Papers/arxiv_2510_16592/ConstructX/Basic.lean`: step sizes `rho0`, `rho1`, `deltaParam`, threshold `m₀ConstructX = 10 ^ 8`, two-stage construction `X0`, `X1`, `XVec`, events `IsBad`, `IsNearBad`, `IsHeavy`, `IsLight`, `IsTActivated`, `IsActivated`, `IsClose`, `ℓ_∞`-bound `prob_XVec_linf_le_half`, non-activated and activated close bounds, and five-way case cover `close_categories`.
- `Papers/arxiv_2510_16592/ConstructX/BadAndNearBad.lean`: close-index expectations for bad, heavy activated, and light near-bad indices (Lemma 5.15, Lemma 5.16, Claim 5.18, Lemma 5.17, Lemma 5.19).
- `Papers/arxiv_2510_16592/ConstructX/AlmostIndep.lean`: almost-independence bound (Lemma 5.20), activated non-near-bad bound (Lemma 5.21), and expected count of close activated non-near-bad indices (Corollary 5.22).
- `Papers/arxiv_2510_16592/ConstructX.lean`: expected close-index bound `expected_isClose_card_le` (Proposition 5.6) and deterministic vector existence `exists_linf_le_half_card_isClose_le` (Proposition 4.2).
- `Papers/arxiv_2510_16592/MainTheorem.lean`: separation lemma `exists_good_X_and_w` (Lemma 4.3), far/close slicing probability bounds (Claim 4.4, Claim 4.5), main lower bounds `card_gt_of_signSlicesAllEdges` and `card_gt_of_booleanCube_slicesAllEdges` (Theorem 1.1), and non-vacuity witness `signSlicesAllEdges_n₀Main_witness`.

## Source-to-Lean Correspondence

| Source Reference | Topic | Lean Declaration(s) |
|:--- |:--- |:--- |
| Theorem 1.1 | Main lower bound on $\{\pm 1\}^n$ and $\{0, 1\}^n$ | `card_gt_of_signSlicesAllEdges`, `exists_threshold_card_gt_of_signSlicesAllEdges`, `card_gt_of_booleanCube_slicesAllEdges`, `exists_threshold_card_gt_of_booleanCube_slicesAllEdges` |
| Definitions 3.1–3.2 | Biased measure `μ_p` and `s` scales of size `δ` | `muP`, `ContainsScales` |
| Lemma 3.3 | Many-scale anti-concentration | `many_scale_anticoncentration`, `many_scale_anticoncentration_fintype` |
| Claim A.1 | Fourth-moment scale interval bound | `uniformBoolCube_scale_magnitude_interval` |
| Claim A.2 | Uniqueness of good-scale flips | `exists_at_most_one_sign_flip_on_scales` |
| Lemma 3.4 | Chernoff–Hoeffding inequality | `chernoff_hoeffding` |
| Theorem 3.5 | Biased Erdős–Littlewood–Offord theorem | `biased_erdos_littlewood_offord` |
| Proposition A.3 | Bobkov–Chistyakov log-concave bound | `MeasureTheory.IsLogConcaveMeasure.measureReal_Icc_le` |
| Lemma 3.6 | Continuous Littlewood–Offord lemma | `continuous_littlewood_offord`, `continuous_littlewood_offord_fin` |
| Proposition 4.1 | Row-rescaling matrix decomposition (`2 ≤ n`) | `exists_matrix_decomposition_with_scales`, `exists_matrix_decomposition_containsScales`, `not_matrix_decomp_fin_one` |
| Proposition 4.2 | Point in `[-1/2, 1/2]^m` far from most hyperplanes | `exists_linf_le_half_card_isClose_le` |
| Lemma 4.3 | Combined `(X, w)` separation on `N₁, N₂` | `exists_good_X_and_w` |
| Claim 4.4 | Slicing bound for `K₁ \ K₁*` | `prob_far_hyperplane_slice_le` |
| Claim 4.5 | Slicing bound averaged over `h ∈ N₁` | `prob_close_hyperplane_slice_le` |
| Definitions 5.1–5.3, 5.5, 5.8–5.10 | Two-stage random vector and event predicates | `rho0`, `rho1`, `deltaParam`, `X0`, `IsBad`, `X1`, `XVec`, `IsClose`, `SVal`, `IsNearBad`, `IsHeavy`, `IsLight`, `IsTActivated`, `IsActivated` |
| Lemma 5.4 | High-probability `‖X‖_∞ ≤ 1/2` bound | `prob_XVec_linf_le_half` |
| Proposition 5.6 | Expected count of close indices `≤ √m / 400` | `expected_isClose_card_le` |
| Claims 5.7, 5.11 | First-stage anti-concentration bounds | `prob_isBad_le`, `prob_eventE1_le` |
| Lemmas 5.12–5.13 | Non-activated and activated close bounds | `prob_not_bad_not_activated_isClose_le`, `prob_activated_and_close_le` |
| Claim 5.14 | Five-way index partition | `close_categories` |
| Lemmas 5.15–5.16 | Bad and heavy activated close bounds | `prob_isBad_and_isClose_le`, `expected_isBad_and_isClose_le`, `expected_isActivated_isHeavy_isClose_le` |
| Claim 5.18, Lemmas 5.17, 5.19 | Light near-bad degree and close bounds | `exists_isBad_nearDeg_le_of_isLight_isNearBad`, `expected_isLight_isNearBad_le`, `expected_isLight_isNearBad_isClose_le` |
| Lemmas 5.20–5.21, Corollary 5.22 | Almost-independence and non-near-bad bounds | `prob_isBad_and_eventE1_le`, `prob_isActivated_and_not_isNearBad_le`, `expected_isActivated_not_isNearBad_isClose_le` |
