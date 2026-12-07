# The Shannon Capacity of Graph Powers (`arXiv:2510.16151v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Shannon Capacity of Graph Powers* by Aida Abiad, Cristina Dalfó, and Miquel Àngel Fiol, strictly inside `namespace Papers.arxiv_2510_16151` and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All statements below refer to the compiled LaTeX source `main.tex` (`arXiv:2510.16151v1`, *The Shannon Capacity of Graph Powers* by Aida Abiad, Cristina Dalfó, and Miquel Àngel Fiol). Every quantitative discrepancy is witnessed by an explicit `sorry`-free counterexample theorem in [`Errata.lean`](Papers/arxiv_2510_16151/Errata.lean) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with the amended statement in the main modules.

### 1. Missing `d ≥ 2` Hypothesis in Corollary 3.3(ii) (`main.tex:465-469`)

- **Source text (`main.tex:465-469`)**: Corollary 3.3(ii) requires only `δ ≥ 2` and lets `θ_i` be the largest eigenvalue `≤ -1`, concluding `Θ(G^2) ≤ H_2 = n (δ + θ_i θ_{i-1}) / ((δ - θ_i)(δ - θ_{i-1}))`.
- **Note**: When `G` has only two distinct eigenvalues (`d = 1`, e.g. `K_3 = cycleGraph 3`), `i = 1`, so `θ_{i-1} = θ_0 = δ`, causing the denominator factor `δ - θ_{i-1}` to vanish (`ratioBoundTwo 3 2 (-1) 2 = 0 < 1 = Θ(K_3^2)`).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_coro_Sha_Hoff_two_k3` establishes the `K_3` counterexample; `isMinorPolynomial_two` and `coro_Sha_Hoff_two` include the missing `3 ≤ numDistinctEigenvalues G` hypothesis (`d ≥ 2`).

### 2. Factor of `2` in Kavi–Newman Threshold & Coxeter Formula (`main.tex:471, 474, 535`)

- **Source text (`main.tex:471, 535`)**: Corollary 3.3(iii) (`main.tex:471`) writes `θ_s ≥ -(δ^2 + δ θ_d - n_t) / (δ (θ_d + 1))` where `n_t` is the number of triangles per vertex (while `main.tex:475, 495` use `2 n_t`, matching `Δ = (A^3)_{uu} = 2 n_t`). Example 3.7 (`main.tex:535`) similarly writes `-(δ - θ_4) / (θ_4 + 1) = √2 - 1`.
- **Note**:
  1. For the Coxeter graph (`δ = 3`, `θ_4 = -1 - √2`, `n_t = 0`), `-(3 - (-1 - √2)) / (-1 - √2 + 1) = 2√2 + 1 ≠ √2 - 1`.
  2. On `(cycleGraph 7)ᶜ` (`n = 7`, `δ = 4 ≥ 3`, `3`-partially walk-regular, `n_t = 3` triangles per vertex), the printed threshold `-(16 + 4 θ_3 - 3) / (4 (θ_3 + 1)) > 0.802` strictly exceeds the largest non-principal eigenvalue `θ_1 ∈ (0.8, 0.802)`, leaving no non-principal eigenvalue `θ_s` satisfying the inequality, whereas the `2 n_t` threshold (`kaviNewmanThreshold`) is `< θ_1`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_coro_Sha_Hoff_three_and_coxeter` proves both counterexamples; `kaviNewmanThreshold`, `isMinorPolynomial_three`, `coro_Sha_Hoff_three`, and `coxeterGraph_kaviNewmanThreshold` use the `2 n_t` numerator and require `4 ≤ numDistinctEigenvalues G`.

### 3. Spectral Radius vs Largest Eigenvalue in Primal Lovász SDP (`main.tex:602-606, 633-636`)

- **Source text (`main.tex:602-606, 633-636`)**: Equation (7) (`main.tex:605`) and the proof of Theorem 3.9 (`main.tex:635`) minimize/evaluate the spectral radius `ρ(A) = max_i |λ_i(A)|` rather than the largest eigenvalue `λ_max(A)` over `LovaszPrimalSet`.
- **Note**:
  1. For the `6`-vertex graph `pendantK5Graph` (`K_5` plus a pendant vertex `0` adjacent only to `1`), `ϑ(G) = 2`, while every matrix `A ∈ LovaszPrimalSet G` has five `1`s in row `0` and thus `2 < √5 ≤ ρ(A)`.
  2. For `C_6 = cycleGraph 6` and its optimal `2`-minor polynomial `f_2 = minorPolyTwo 2 1 (-1)`, `tr(f_2(A)) = 2`, whereas `primalMinorMatrix C_6 f_2` has eigenvalue `-4` (eigenvector `[1, -1, 1, -1, 1, -1]`), so `4 ≤ ρ(A_2) ≠ 2`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_lovasz_primal_spectralRadius` proves both facts; `LovaszTheta.lean` formalizes (7) and Theorem 3.9 using `Matrix.IsHermitian.maxEigenvalue` (`λ_max`).

### 4. Even-Cycle Lovász Theta Example (`main.tex:663`)

- **Source text (`main.tex:663`)**: Lists `ϑ(C_n) = 2` for even `n`.
- **Note**: Substituting `θ_d = -2` and `δ = 2` into `n (-θ_d) / (δ - θ_d)` gives `n / 2` (which equals `2` only for `n = 4`). For `n = 6`, `ϑ(C_6) = 3 ≠ 2`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_lovaszTheta_even_cycle` proves `ϑ(C_6) = 3 ≠ 2`; `lovaszTheta_cycleGraph_even` and `shannonCapacity_cycleGraph_even` prove the sharp `n / 2` evaluation for all even `n ≥ 4`.

### 5. Multiplicity Sum in Theorem 4.3 (`main.tex:813`)

- **Source text (`main.tex:813`)**: Writes `Θ(G^k) ≤ rank s_k(A) = |{m_i : s_k(θ_i) ≠ 0}|`.
- **Note**: Taking the set cardinality rather than summing multiplicities `∑_{s_k(θ_i) ≠ 0} m_i` undercounts repeated eigenvalues. On `C_5 = cycleGraph 5` (`3` distinct eigenvalues `{2^1, (2 cos(2π/5))^2, (2 cos(4π/5))^2}`), every `1`-feasible Shannon polynomial `(I, s)` has `|{i | s(θ_i) ≠ 0}| = 2 < √5 = Θ(C_5)`, and `greedyShannonPoly C_5 1` has matrix rank `3 ≠ 2`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_shannonPoly_supportCard` proves both statements; `IsShannonPolyFeasible.rank_aeval_adjMatrix` and `shannonCapacity_graphPower_le_of_isShannonPolyFeasible` formalize the multiplicity-sum bound.

### 6. SRG Eigenvalue `τ` Typo and `μ < k` Condition (`main.tex:831, 837`)

- **Source text (`main.tex:831, 837`)**: Line `831` prints `τ = (a - c + √Δ) / 2` (identical to `θ`), and line `837` asserts `R(G) ≤ min{1 + m(θ), 1 + m(τ)}` for strongly regular graphs without excluding `μ = k` (`θ = 0`).
- **Note**: On `K_{3,3} = completeBipartiteGraph (Fin 3) (Fin 3)` (`SRG(6, 3; 0, 3)` with `μ = k = 3`), the true smaller eigenvalue is `τ = -3` (not `0`), `A - θ I = A` has zero diagonal and does not fit `K_{3,3}`, and `min(1 + m(θ), 1 + m(τ)) = min(5, 2) = 2 < 3 ≤ R_ℝ(K_{3,3})`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_srg_tau_and_minRank` proves the `K_{3,3}` counterexample; `isSRGWith_haemersMinRank_le_theta` holds unconditionally (for `0 < μ`, `k + 1 < n`), while `isSRGWith_haemersMinRank_le_tau` and `isSRGWith_haemersMinRank_le_min` require `μ < k`.

### 7. Table 2 Row `k = 1`: `tr f_1` and `Θ(G^1)` on Coxeter (`main.tex:547`)

- **Source text (`main.tex:547`)**: Table 2 row `k = 1` lists `tr f_1 = 12.4852`, `α_1 = 12`, and `Θ(G^1) = 12.4852`.
- **Note**:
  1. For the Coxeter graph (`n = 28`, `δ = 3`, `θ_4 = -1 - √2`), the exact trace of `f_1` (`coxeterMinorPolyOne`) is `4 + 6√2 ≈ 12.48528137... > 12.4852`, so `12.4852` is truncated rather than rounded to `12.4853` (`4 + 6√2 ≠ 12.4852`).
  2. Since `α_1(C) = 12 < 4 + 6√2 = H_1`, the ratio bound yields only `12 ≤ Θ(C) ≤ 4 + 6√2`, and reporting `12.4852` as an equality in the `Θ(G^k)` column is unproved.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_coxeter_table2_k1` proves `minorPolyTrace coxeterGraph coxeterMinorPolyOne = 4 + 6 * Real.sqrt 2`, `12.4852 < 4 + 6 * Real.sqrt 2`, `4 + 6 * Real.sqrt 2 ≠ 12.4852`, and `coxeterGraph.distIndepNum 1 = 12 < 4 + 6 * Real.sqrt 2`; `coxeterGraph_indepNum_one_and_hoffman` and `coxeterMinorPolyOne_spec` establish the exact upper bound `Θ(C) ≤ 4 + 6√2 < 13`.

### 8. Normalization of `1`-Shannon Polynomials on McLaughlin & Schläfli (`main.tex:819, 824`)

- **Source text (`main.tex:818-824`)**: For the first subconstituent of the McLaughlin graph (`SRG(112, 30; 2, 10)`, spectrum `{30, 2^{90}, -10^{21}}`), `main.tex:823-824` states without qualification: *"Then, the 1-Shannon polynomial is `s_1(x) = \frac{1}{28}(x - 2)`."* For the Schläfli complement (`SRG(27, 10; 1, 5)`, spectrum `{10, 1^{20}, -5^6}`), `main.tex:818-819` writes *"up to a multiplicative constant, to the Shannon polynomial `s_1(x) = \frac{1}{20}(1 - x)`."*
- **Note**: Under (10) (`main.tex:753`) and `Algorithm 1` (`main.tex:796-798`), a feasible Shannon polynomial `s_1` satisfies `∑_{i=0}^d m_i s_1(θ_i) = 1` (giving constant diagonal `(s_1(A))_{uu} = 1 / n` on `1`-partially walk-regular graphs).
  1. On McLaughlin (`n = 112`), `s_M(x) = (x - 2) / 28` yields weighted sum `∑ m_i s_M(θ_i) = (1·28 + 90·0 + 21·(-12)) / 28 = -8 ≠ 1` (only `m_0 (θ_0 - 2) = 28` was used as the denominator rather than `tr(A - 2I) = -224`) and diagonal `(s_M(A))_{uu} = -2/28 ≠ 1/112`. The normalized `1`-Shannon polynomial `greedyShannonPoly G 1` is `-(224)⁻¹ (x - 2)`.
  2. On Schläfli (`n = 27`), `s_S(x) = (1 - x) / 20` yields weighted sum `27/20 ≠ 1` and diagonal `1/20 ≠ 1/27`; its normalized `1`-Shannon polynomial `greedyShannonPoly G 1` is `(27)⁻¹ (1 - x) = -(27)⁻¹ (x - 1)`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_16151.erratum_shannonPoly_schlafli_and_mclaughlin` proves `¬ IsShannonPolyFeasible G 1 I s` for every `I` on both graphs together with the exact weighted sums (`-8`, `27/20`) and diagonals (`-2/28`, `1/20`), while `mclaughlinSubconstituent_haemers_vs_hoffman` and `schlafliComplement_haemers_vs_hoffman` prove the normalized `1`-Shannon polynomials, ranks (`22`, `7`), and Shannon capacity bounds (`Θ ≤ 22`, `Θ ≤ 7`).

### 9. Minor Notation, Prose, and Figure-Legend Notes (`main.tex:509, 533, 566`)

- **Corollary 3.5 (`main.tex:509`)**: Writes `α_i = α(G)` for `α(G^i)`; `coro_Shannon_eq_Hoffman_{one,two,three}` use `G.distIndepNum i`.
- **Example 3.7 (`main.tex:533`)**: Prose mentions `θ_4 = -1 - √2` in place of `θ_2 = √2 - 1` when evaluating (4) (both pairs yield `H_2 = 7`), whereas Table 2 and `coxeterMinorPolyTwo` use the adjacent eigenvalues `{θ_2, θ_3} = {√2 - 1, -1}`.
- **Figure 3 legend (`main.tex:566`, `minorpolsC.pdf`)**: The caption reads `{1,2,4}-minor polynomials`, which accurately describes the three plotted curves `f_1(x)` (red), `f_2(x)` (blue), and `f_4(x)` (green, having all four non-principal eigenvalues `-1 - √2, -1, √2 - 1, 2` as roots, `y`-intercept `2/56`, and local minimum near `x = 1.5`). The discrepancy lies solely in `minorpolsC.pdf`'s internal plot legend, which mislabels the green curve `f_4(x)` as `f3(x)`.

## Source & Attribution

- **Title**: *The Shannon Capacity of Graph Powers*
- **Author(s)**: Aida Abiad, Cristina Dalfó, Miquel Àngel Fiol
- **Copyright**: Copyright © 2025 Aida Abiad, Cristina Dalfó, Miquel Àngel Fiol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16151 (`arXiv:2510.16151v1`); DOI: https://doi.org/10.1109/tit.2025.3628011; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, examples, and figure-referenced constructions in `main.tex` (§1–§4) are formalized under standard Lean axioms with zero `sorry`s. Minor statement, proof-detail, and figure-caption discrepancies in the source preprint are amended in the main theorems and accompanied by explicit counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2510_16151/Errata.lean). The Appendix (`main.tex:1156-1675`) consists strictly of empirical SageMath computational tables and is not part of the theorem scope.

## Module Structure

| Module | Mathematical Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2510_16151/Defs.lean) | `IsPartiallyDistanceRegular`, ordered distinct eigenvalues `distinctEigenvalues`, minor polynomial LP feasibility `IsMinorPolyFeasible` / `IsMinorPolynomial`, explicit minor polynomials, `LovaszPrimalSet`, `FitsGraph`, `haemersMinRank`, `IsShannonPolyFeasible` / `IsShannonPolynomial` |
| [`RatioBound.lean`](Papers/arxiv_2510_16151/RatioBound.lean) | §1 ratio-type bound (`ratioBound_acf19`), §2 girth & `k`-PDR partial walk-regularity criteria, §3.1 divided-difference LP equivalence, dual-SDP `Θ(G^k) ≤ tr(f(A))`, explicit `k = 0, 1, 2, 3, d` minor polynomials, `coro_Sha_Hoff_{one,two,three}`, `coro_Shannon_eq_Hoffman_*`, antipodal DRG power theorem |
| [`LovaszTheta.lean`](Papers/arxiv_2510_16151/LovaszTheta.lean) | §3.2 Lovász primal SDP (`Matrix.IsHermitian.maxEigenvalue` over `LovaszPrimalSet`), `ϑ(G^k) ≤ tr(f(A))`, Lovász–Hoffman bound, exact `ϑ(C_n)` (odd & even), capacity sandwich, Schrijver–Lovász equality `ϑ(G) = H_1` on SRGs |
| [`HaemersRank.lean`](Papers/arxiv_2510_16151/HaemersRank.lean) | §4 Haemers minimum-rank bound, polynomial rank bound, spectral rank formula, greedy MILP Algorithm 1 (`greedyShannonPoly`), repaired Shannon polynomial bound `Θ(G^k) ≤ ∑_{s(θ_i) ≠ 0} m_i`, SRG bounds `R_ℝ(G) ≤ min(1+m(θ), 1+m(τ))`, `PG(5, q)` rank-vs-Hoffman separation |
| [`Coxeter.lean`](Papers/arxiv_2510_16151/Coxeter.lean) | Exact `28`-vertex Coxeter graph (`Fin 7 × Fin 4`), `3`-regularity, connectedness, `k`-partial walk-regularity, and full spectrum `{3^1, 2^8, (√2 - 1)^6, (-1)^7, (-1 - √2)^6}` |
| [`CoxeterBounds.lean`](Papers/arxiv_2510_16151/CoxeterBounds.lean) | Coxeter exact `α_1..α_4`, `Θ(C^k) = ϑ(C^k)` (`k = 2, 3, 4`), Kavi–Newman threshold `√2 - 1`, minor polynomials `f_1, f_2, f_3, g_3, f_4`, greedy Shannon polynomials `s_1, s_2, s_3, s_4` |
| [`EllipticQuadric.lean`](Papers/arxiv_2510_16151/EllipticQuadric.lean) | Characteristic-uniform `Q^-(5, q)` elliptic quadric in `PG(5, q)` over every finite field `F` (including `char F = 2`), proving `IsSRGWith ((q^3+1)(q+1)) (q(q^2+1)) (q-1) (q^2+1)` |
| [`Examples.lean`](Papers/arxiv_2510_16151/Examples.lean) | `C_5` (`Θ(C_5) = √5`), hypercube powers `Q_d^{d-1} ≃ CP(2^{d-1})` and `Q_3^2` (Figure 2), Schläfli complement (`q = 2`) & McLaughlin subconstituent (`q = 3`) spectra and `1`-Shannon polynomials, and joint non-vacuity `ellipticQuadric_joint_nonvacuity` |
| [`Errata.lean`](Papers/arxiv_2510_16151/Errata.lean) | Explicit counterexample theorems for all eight quantitative source discrepancies logged in `## Formalization Notes` |

## Key Paper Results

- **Ratio-Type & Partial Walk-Regularity (`§1–§2`, `RatioBound.lean`)**: `ratioBound_acf19`, `IsRegularOfDegree.isPartiallyWalkRegular_girth`, `IsPartiallyDistanceRegular.isPartiallyWalkRegular_two_mul`.
- **Minor Polynomials & Ratio Bounds (`§3.1`, `RatioBound.lean`)**: `isMinorPolyFeasibleEquivDividedDiff`, `shannonCapacity_graphPower_le_minorPolyTrace`, `isMinorPolynomial_{zero,one,two,three,hoffman}`, `coro_Sha_Hoff_{one,two,three}`, `antipodal_distanceRegular_graphPower_shannonCapacity`.
- **Lovász Theta & Strongly Regular Equality (`§3.2`, `LovaszTheta.lean`)**: `lovaszTheta_eq_sInf_maxEigenvalue`, `lovaszTheta_graphPower_le_minorPolyTrace`, `lovaszTheta_cycleGraph_odd`, `lovaszTheta_cycleGraph_even`, `isSRGWith_lovaszTheta_eq_hoffmanRatio`.
- **Haemers Rank, Shannon Polynomials & Elliptic Quadrics (`§4`, `HaemersRank.lean`, `EllipticQuadric.lean`)**: `shannonCapacity_le_haemersMinRank`, `rankTypeBound_graphPower`, `greedyShannonPoly_isShannonPolynomial`, `shannonCapacity_graphPower_le_of_isShannonPolyFeasible`, `isSRGWith_haemersMinRank_le_min`, `ellipticQuadric_haemersMinRank_lt_hoffman`, `ellipticQuadricGraph_isSRGWith`.
- **Concrete Realizations & Coxeter Graph (`CoxeterBounds.lean`, `Examples.lean`)**: `coxeterGraph_indepNum_one_and_hoffman`, `coxeterMinorPolyOne_spec`, `coxeterGraph_square_capacity`, `coxeterMinorPolyTwo_spec`, `coxeterGraph_cube_capacity_and_minorPolys`, `coxeterGraph_fourth_capacity`, `coxeterGraph_shannonPolynomials`, `cycleGraph_five_shannonCapacity`, `hypercubeGraph_power_capacity_and_spectrum`, `hypercubeGraph_three_two_fig`, `schlafliComplement_haemers_vs_hoffman`, `mclaughlinSubconstituent_haemers_vs_hoffman`, `ellipticQuadric_joint_nonvacuity`.
