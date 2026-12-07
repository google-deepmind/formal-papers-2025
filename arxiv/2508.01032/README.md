# Service Time Window Design in Last-Mile Delivery

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical mathematical results in Davod Hosseini, Borzou Rostami, and
Mojtaba Araghi, *"Service Time Window Design in Last-Mile Delivery"* (`arXiv:2508.01032`).

## Formalization Notes

All source locations below refer to the compiled LaTeX source of Davod Hosseini, Borzou Rostami,
and Mojtaba Araghi, *"Service Time Window Design in Last-Mile Delivery"* (`arXiv:2508.01032`).
Compiling counterexamples on canonical carriers satisfying the paper's standing assumptions live in
[`Errata.lean`](Papers/arxiv_2508_01032/Errata.lean) under standard Lean axioms.

---

### 1. Proposition 2 Joint-Confidence Formula at the Equality Boundary (`FullyKnown.tex:55-64`)

- **Source statement**: Proposition 2 assumes
  `a_w^k / a_ℓ^k + a_w^k / a_u^k ≤ 1` and characterizes the optimal time window `[ℓ̄^k, ū^k]` as
  `max {ℓ^k : Pr(ℓ^k ≤ τ^k(y^k, t̃) ≤ ū^k) ≥ 1 - a_w^k / a_ℓ^k - a_w^k / a_u^k}` and
  `min {u^k : Pr(ℓ̄^k ≤ τ^k(y^k, t̃) ≤ u^k) ≥ 1 - a_w^k / a_ℓ^k - a_w^k / a_u^k}`.
- **Note**: When equality holds (`a_w^k / a_ℓ^k + a_w^k / a_u^k = 1`), the right-hand
  confidence threshold equals `0`. Every probability is nonnegative, so the inequality is vacuous:
  the unrestricted confidence sets equal `ℝ` (neither has a greatest or least element), and when
  restricted to `[0, ∞)` the upper set equals `[0, ∞)`, whose minimum `0` need not equal the
  unique optimal upper bound `ū^k`.
- **Counterexample (`Errata.lean`)**: `prop2_equality_counterexample` constructs `τ = t_1` on
  `EuclideanSpace ℝ (Fin 1)` distributed uniformly on `(1, 2)` with `(a_w, a_ℓ, a_u) = (1/2, 1, 1)`
  (`a_w/a_ℓ + a_w/a_u = 1`). The unique optimal window is `(ℓ̄, ū) = (3/2, 3/2)`, while the
  unrestricted joint-confidence sets have no `max`/`min` and the nonnegative upper set attains its
  minimum at `0 ≠ 3/2`.
- **Amended formalization**: `stochOptLower_isGreatest_confidence` and
  `stochOptUpper_isLeast_confidence` in [`FullyKnown.lean`](Papers/arxiv_2508_01032/FullyKnown.lean) establish the
  joint-confidence extremal characterizations under the strict condition
  `a_w / a_ℓ + a_w / a_u < 1`, while the marginal characterizations (`stochOptLower_isGreatest_marginal`,
  `stochOptUpper_isLeast_marginal`) hold whenever `a_w / a_ℓ + a_w / a_u ≤ 1`.

---

### 2. Proposition 4 Wing Multiplier for Non-Unit Penalties (`PartiallyKnown.tex:48-57`)

- **Source statement**: Proposition 4 (`eq:optimal-time-window`, `eq:lbar_robust`,
  `eq:ubar_robust`) writes the optimal DRO window over `ℱ_{(μ̄, C̄)}` as
  `ℓ̄^k = (y^k)ᵀ μ̄ - ((a_ℓ^k - 2 a_w^k) / √(1 - (a_ℓ^k - 2 a_w^k)^2)) √((y^k)ᵀ C̄ y^k)`
  and
  `ū^k = (y^k)ᵀ μ̄ + ((a_u^k - 2 a_w^k) / √(1 - (a_u^k - 2 a_w^k)^2)) √((y^k)ᵀ C̄ y^k)`.
- **Note**: The denominator `√(1 - (a_P^k - 2 a_w^k)^2)` specializes to `a_P^k = 1`
  (`P ∈ {ℓ, u}`). For general penalty weights `a_w^k, a_ℓ^k, a_u^k ∈ (0, 1]` satisfying
  `a_w^k / a_ℓ^k < 1/2` and `a_w^k / a_u^k < 1/2`, the first-order optimality condition
  `a_w^k = (1/2) a_P^k (1 ± δ / √(σ^2 + δ^2))` yields denominator
  `√((a_P^k)^2 - (a_P^k - 2 a_w^k)^2) = 2 √(a_w^k (a_P^k - a_w^k))`, so the exact wing multiplier is
  `(a_P^k - 2 a_w^k) / (2 √(a_w^k (a_P^k - a_w^k)))` and the optimal cost coefficient is
  `√(a_w^k (a_P^k - a_w^k))`. When `a_P^k < 1`, the `1 - (a_P^k - 2 a_w^k)^2` formula yields a
  strictly suboptimal window.
- **Counterexample (`Errata.lean`)**: `prop4_nonunit_counterexample` exhibits a 2-arc correlated
  positive-definite covariance matrix `C = [[2, 1/2], [1/2, 1]]`, `μ = (10, 10)`, `y = (1, 1)`, and
  weights `(a_w, a_ℓ, a_u) = (1/10, 1/2, 1/2)` (`a_w/a_ℓ = a_w/a_u = 1/5 < 1/2`). Both windows are
  feasible, and the paper's stated formula gives worst-case cost `41 / (5 √91) > 4 / 5`, strictly
  exceeding the exact optimal cost `4 / 5` attained by `(droOptLower, droOptUpper)`.
- **Amended formalization**: `droWingCoeff`, `droOptLower`, `droOptUpper`, and
  `isMin_fixedMomentCost_droOpt_feasible` in [`DistributionallyRobust.lean`](Papers/arxiv_2508_01032/DistributionallyRobust.lean)
  establish exact global optimality for arbitrary `a_ℓ, a_u ∈ (0, 1]`, with
  `droWingCoeff_one` recovering the paper's formula when `a_P = 1`.

---

### 3. Proposition 6 Mean-Ambiguity Drift and Lower-Bound Nonnegativity (`Integrated.tex:155-175`, `AppendixF.tex:21-29`)

- **Source statement**: Proposition 6 (`theorem:Robust2-2`, `eq:RM2`) and Appendix D state that
  the integrated DRO model `OM` over the ambiguity set `𝔻` (parameterized by `(α₁, α₂)` and
  estimates `(μ̂, Ĉ)`) is equivalent to minimizing
  `∑_{k ∈ V₀} (Γ_ℓ^k + Γ_u^k) √((y^k)ᵀ (Ĉ + α₂ I_{|A|}) y^k)` subject to `(x, y) ∈ S_{xy}` and
  `μ̂ᵀ x + √(α₁ xᵀ Ĉ x) ≤ TB`, omitting the nonnegativity constraints `0 ≤ ℓ^k ≤ u^k` in the
  inner maximization step. Two discrepancies arise:
  1. **Omitted `α₁ > 0` objective term (and unit-weight `Γ` specialization)**: Evaluating the
     worst-case earliness and tardiness over `𝔻` produces a worst-case mean shift of
     `+√(α₁ (y^k)ᵀ Ĉ y^k)` in tardiness and `-√(α₁ (y^k)ᵀ Ĉ y^k)` in earliness. Because the two
     extremal means lie on opposite boundaries of the mean ellipsoid `𝒰_{μ̂}`, minimizing the
     worst-case window cost shifts the optimal upper and lower bounds outward by
     `√(α₁ (y^k)ᵀ Ĉ y^k)`, adding the exact term `2 a_w^k √(α₁ (y^k)ᵀ Ĉ y^k)` to each customer's
     objective whenever `α₁ > 0`. In addition, matching Proposition 4, `Γ_P^k` in `eq:RM2` uses the
     `a_P^k = 1` specialization `(a_P^k - (a_P^k - 2 a_w^k)^2) / (2 √(1 - (a_P^k - 2 a_w^k)^2))`
     rather than the general-weight multiplier `√(a_w^k (a_P^k - a_w^k))`.
  2. **Window nonnegativity `0 ≤ ℓ̄^k`**: Dropping `0 ≤ ℓ^k` from the inner DRO problem leaves
     `droAmbiguityOptLower` unconstrained; if arrival means are small relative to the robust
     standard deviation and `α₁` drift, the unconstrained optimizer `ℓ̄^k` can be strictly negative
     and hence infeasible for `OM`.
- **Counterexamples (`Errata.lean`)**:
  - `prop6_alpha1_counterexample` constructs a 3-vertex complete network instance with `Ĉ = I`,
    `μ̂ = 100`, `a_w = 1/4`, `a_ℓ = a_u = 1`, `α₁ = 1 > 0`, `α₂ = 3 > 0`, and `TB = 500`, where the
    witnessing cycle `[0, 1, 2]` satisfies `0 ≤ droAmbiguityOptLower` while the paper's
    `rmPaperObj` infimum satisfies `sInf RM_paper < 10 √(3/16) < 1 + 8 √(3/16) ≤ sInf OM_DRO`.
  - `prop6_order_violation_counterexample` exhibits a feasible 3-vertex cycle `[0, 1, 2]` with
    `μ̂ = 1`, `Ĉ = I`, `α₁ = 1 > 0`, `α₂ = 3 > 0`, `a_w = 1/10`, `a_ℓ = a_u = 1/2`
    (`a_w/a_ℓ < 1/2`, `a_w/a_u < 1/2`), giving `droAmbiguityOptLower = -3/2 < 0` (`¬ IsWindowFeasible`)
    and a strict optimal-value separation `sInf RM_exact ≤ 1 + √2 < 1 + √2 + 1/10 ≤ sInf OM_DRO`.
- **Amended formalization**: `omDRO_equiv_rmExact` in [`IntegratedRobust.lean`](Papers/arxiv_2508_01032/IntegratedRobust.lean)
  proves exact equivalence between `OM` and the deterministic conic model using `rmExactObj` (which
  includes `2 a_w^k √(α₁ (y^k)ᵀ Ĉ y^k)` and the general `√(a_w^k (a_P^k - a_w^k))` wing
  coefficients) whenever feasible routes induce nonnegative unconstrained lower bounds
  `0 ≤ droAmbiguityOptLower`. The corollary `omDRO_equiv_rmPaper_of_zero_alpha1_unit_weights`
  recovers the paper's `rmPaperObj` exactly when `α₁ = 0`, `a_ℓ^k = a_u^k = 1`, and lower-bound
  nonnegativity holds.

---

### 4. Outer-Approximation Subgradient Diagonal Term (`Integrated.tex:220`)

- **Source statement**: For `φ^k(y) = √((y^k)ᵀ (Ĉ + α₂ I_{|A|}) y^k)` (`eq:MP2_phi`) and
  `C̿ = Ĉ + α₂ I_{|A|}`, the outer-approximation subgradient formula at `Integrated.tex:220` writes
  the numerator for arc `a = (i, j)` as
  `σ_{ij}^2 ŷ_{ij}^k + ∑_{a' ≠ a} C̿_{ijrs} ŷ_{rs}^k` (using the nominal diagonal entry
  `σ_{ij}^2 = Ĉ_{aa}` instead of `C̿_{aa} = σ_{ij}^2 + α₂`).
- **Note**: Differentiating `√((y^k)ᵀ C̿ y^k)` with respect to `y_{ij}^k` requires the
  diagonal entry `C̿_{aa} = σ_{ij}^2 + α₂` of `Q = Ĉ + α₂ I_{|A|}`. Omitting `+ α₂` on the diagonal
  when `α₂ > 0` violates the subgradient inequality `φ^k(y) ≥ φ^k(ŷ) + ŝᵀ (y - ŷ)` and can cut
  off feasible, strictly better solutions in `MP(RM)`.
- **Counterexample (`Errata.lean`)**: `paperOA_cut_invalid_fin3` constructs an instance on the
  complete 3-vertex digraph with `Ĉ = I`, `μ̂ = 10`, `α₁ = 1 > 0`, `α₂ = 10 > 0`, `TB = 50`, and
  `Q = 11 I`. Evaluating the stated formula at cycle `[0, 1, 2]` and customer `k = 2` yields the cut
  `20 / √22 > √11`, strictly cutting off the feasible reverse cycle `[0, 2, 1]`, which has strictly
  lower objective value `√11 < √22`.
- **Amended formalization**: `robStdDevGrad` in [`IntegratedRobust.lean`](Papers/arxiv_2508_01032/IntegratedRobust.lean)
  uses `(Q *ᵥ y_hat) a / robStdDev Q y_hat` (with diagonal entry `Q a a = Ĉ a a + α₂`), proved via
  `hasGradientAt_robStdDev`, `robStdDev_subgrad_cut`, and `mprm_oaCut_valid`.

## Source & Attribution

- **Title**: *Service Time Window Design in Last-Mile Delivery*
- **Author(s)**: Davod Hosseini, Borzou Rostami, Mojtaba Araghi
- **Copyright**: Copyright © 2025 Davod Hosseini, Borzou Rostami, Mojtaba Araghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.01032 (`arXiv:2508.01032v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All analytical definitions, optimization formulations, structural
  theorems, extensions, decomposition cuts, PSD covariance generation, and non-vacuity witnesses in
  Sections 1–3 and Appendices A–E of `arXiv:2508.01032`.
- **Omitted computational benchmarks**: Section 4 (`ComputationalStudy.tex`, numerical experiments on
  the `IG-1`–`IG-6` and `R101` datasets, Figures 2–8) and Appendix F (`AppendixG.tex`, Tables 1–4)
  report empirical Python/CPLEX runtime and optimality-gap benchmarks and are outside the formal
  mathematical scope.
- **Source discrepancies repaired**: Four compiled-source statement discrepancies (the equality case
  in Proposition 2, the non-unit penalty denominator in Proposition 4, the omitted `α₁ > 0` term
  and lower-bound nonnegativity condition in Proposition 6, and the `α₂` diagonal entry in the
  outer-approximation subgradient) are amended in the main theorems and accompanied by compiling
  counterexamples in [`Errata.lean`](Papers/arxiv_2508_01032/Errata.lean). See `## Formalization Notes` for details.

## Module Structure

| Paper Section / Source | Module | Key Formalized Content |
|:--- |:--- |:--- |
| Sec. 2 & Sec. 3 (`ServiceDesign.tex`, `Integrated.tex:9-27`) | [`Network.lean`](Papers/arxiv_2508_01032/Network.lean) | `NetworkArc`, `Customer`, `TimeWindowWeights`, `arrivalTime`, `earliness`, `tardiness`, `windowCost`, Hamiltonian `IsRouteFlow` (`S_xy`) equivalence |
| Sec. 2.1 & App. A (`FullyKnown.tex:1-66`, `AppendixB.tex`) | [`FullyKnown.lean`](Papers/arxiv_2508_01032/FullyKnown.lean) | Lemma 1 differentiability and $C^1$ regularity, Prop. 1 convexity and diagonal Hessian, Prop. 2 quantile/confidence optimality (`stochOptLower`, `stochOptUpper`) |
| Sec. 2.1 (SAA), App. B–C, Sec. 3.1 (`FullyKnown.tex:69-135`, `Integrated.tex:64-135`, `AppendixC.tex`, `AppendixD.tex`) | [`SampleApprox.lean`](Papers/arxiv_2508_01032/SampleApprox.lean) | SAA LP bridge, `critIdx1`/`critIdx2`, Prop. 3 closed-form optimality, `SM`/`MP(SM)` equivalence (`sm_equiv_mpsm`), Prop. 5 Benders cuts |
| Sec. 2.1.1 & Sec. 3.1.1 (`FullyKnown.tex:144-172`, `Integrated.tex:136-139`) | [`FixedLength.lean`](Papers/arxiv_2508_01032/FixedLength.lean) | Extension 1 continuous & SAA fixed-width windows `[ℓ^k, ℓ^k + w]`, coupled multi-customer LP duality, `SM`/`MP(SM)` equivalence, Benders cuts |
| Sec. 2.1.2 & Sec. 3 Remark (`FullyKnown.tex:179-234`, `Integrated.tex:28-39`) | [`WaitingPolicy.lean`](Papers/arxiv_2508_01032/WaitingPolicy.lean) | Extension 2 recursive service start times `recStartTime` and unrolling, waiting cost convexity, SAA LP reformulation, quantile-link disruption, multi-vehicle cutset `IsMultiVehicleRouteFlow` |
| Sec. 2.2 (`PartiallyKnown.tex`) | [`DistributionallyRobust.lean`](Papers/arxiv_2508_01032/DistributionallyRobust.lean) | `FixedMomentFamily`, `MomentAmbiguitySet`, spectral realizability, Scarf minimax worst-case expectations, repaired Prop. 4 closed-form windows and comparative statics |
| Sec. 2.2, Sec. 3.2, App. E (`PartiallyKnown.tex:14-35`, `Integrated.tex:143-175`, `AppendixF.tex`, `AppendixI.tex`) | [`RobustAmbiguity.lean`](Papers/arxiv_2508_01032/RobustAmbiguity.lean) | `MeanEllipsoid` and `CovFrobeniusBall` extrema, `droAmbiguityCost` worst-case optimality over `MomentAmbiguitySet`, Appendix E PSD covariance construction (`generatedCorrMatrix`, `generatedCovMatrix`) |
| Sec. 3.2 & App. D (`Integrated.tex:143-223`, `AppendixF.tex`) | [`IntegratedRobust.lean`](Papers/arxiv_2508_01032/IntegratedRobust.lean) | Integrated `OM`/`RM`/`RM'` equivalence (`omDRO_equiv_rmExact`), `ProperCone.secondOrderCone` formulation and SOCP convexity, outer-approximation `MP(RM)` (`rm_equiv_mprm`) and exact subgradient cuts |
| Compiled-source discrepancies | [`Errata.lean`](Papers/arxiv_2508_01032/Errata.lean) | `prop2_equality_counterexample`, `prop4_nonunit_counterexample`, `prop6_alpha1_counterexample`, `prop6_order_violation_counterexample`, `paperOA_cut_invalid_fin3` |

## Building

From the repository root:

```bash
lake build
```
