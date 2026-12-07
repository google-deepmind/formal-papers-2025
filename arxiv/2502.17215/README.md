# Multivariate Rényi Inaccuracy Measures Based on Copulas

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Shital Saha, Suchandan Kayal
- **Title**: *Multivariate Rényi inaccuracy measures based on copulas: properties and application*
- **Source**: [arXiv:2502.17215](https://arxiv.org/abs/2502.17215) (`arXiv:2502.17215v1`)
- **Verification status**: Lean 4 formalization of the analytical theory in Sections 1–6 and the
  trivariate copula dominance results of Section 7, proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Verification Boundary

Every definition and theorem in Sections 1–5, together with the semiparametric consistency
framework of Section 6 and the trivariate copula constructions of Sections 6–7, is formalized on
canonical measure-theoretic and copula types (`MultivariateCopula`, `multivariateSklarCopula`,
`survivalSklarCopula`, `coCopula`, `dualCopula`, `LowerOrthantLe`, `UpperOrthantLe`).

Scope boundaries for numerical/empirical components:
- Numerical plots (`Figures 1–3`), Monte Carlo simulation runs (`Section 6`, `Table 1`), empirical
  data fitting on the Pima Indians Diabetes data set (`Section 7`, `Table 2`), and numerical
  quadrature table entries (`Table 3`) are not executed numerically in Lean. Instead, Lean proves
  the exact analytical integral formulas (`Example 3.1`, `Example 4.1`, `Example 5.1`),
  consistency theorems under convergent parameter estimators (`Section 6`), and positivity and
  stochastic-dominance inequalities for the `Table 2` fitted trivariate Joe, Gumbel–Hougaard, Frank,
  and Product copulas (`Section 7`).
- In particular, under the copula-only semiparametric formula (`eq6.1` / `eq2.2`) at `γ = 3`,
  `pima_joe_le_product` proves `CCRI_3(pimaJoe, pimaFrank) ≤ CCRI_3(pimaProduct, pimaFrank)` via
  the pointwise dominance `joeCopula3_ge_indep`, whereas `Table 3` prints `4.328715 > 2.767670`
  (Section 7 does not state whether distinct marginal transformations were applied).

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (`eq1.1`–`eq1.8`), Section 2 (survival Sklar, co/dual copulas, radial symmetry, `≤_{LO}`, `≤_{UO}`) | [Basic.lean](Papers/arxiv_2502_17215/Basic.lean) | `renyiFactor`, `kerridgeInaccuracy`, `nathRenyiInaccuracy`, `cumResidualInaccuracy`, `cumPastInaccuracy`, `survivalSklarCopula`, `coCopula`, `dualCopula`, `IsRadiallySymmetricLaw`, `LowerOrthantLe`, `UpperOrthantLe`, `cubeRenyiInaccuracy` |
| Section 3 (`eq2.1`–`eq2.3`, `eq1.25`), Example 3.1, Proposition 3.1 | [Cumulative.lean](Papers/arxiv_2502_17215/Cumulative.lean) | `ccri`, `ccre`, `cci`, `ccre_pos_of_one_lt`, `ccre_neg_of_lt_one`, `ccre_nonpos_of_lt_one`, `amhCopula`, `ccri_fgm_amh_exp_eq`, `cci_fgm_amh_exp_eq`, `exists_measure_sklarCopula_expMeasure`, `prop3_1_counterexample`, `prop3_1_repaired_of_one_lt`, `prop3_1_repaired_of_lt_one` |
| Section 3, Propositions 3.2–3.6 | [CumulativeComparison.lean](Papers/arxiv_2502_17215/CumulativeComparison.lean) | `prop3_2_partA`, `prop3_2_partB`, `prop3_3_of_one_lt`, `prop3_3_repaired_of_lt_one`, `prop3_4_of_one_lt`, `prop3_4_repaired_of_lt_one`, `prop3_5`, `prop3_6_A`, `prop3_6_B`, `prop3_6_C_repaired`, `prop3_6_D_repaired` |
| Section 4 (`eq4.1`–`eq4.3`, `eq1.26`), Example 4.1, Propositions 4.1–4.2 | [Survival.lean](Papers/arxiv_2502_17215/Survival.lean), [SurvivalExample41.lean](Papers/arxiv_2502_17215/SurvivalExample41.lean) | `scri`, `scre`, `sci`, `scre_pos_of_one_lt`, `scre_neg_of_lt_one`, `scre_nonpos_of_lt_one`, `scriFgmAmhIntegrableCond`, `integrable_scri_fgm_amh_exp_iff`, `example4_1_not_integrable`, `scri_fgm_amh_exp_eq`, `scri_fgm_amh_exp_eq_of_one_le`, `scri_fgm_amh_exp_eq_of_neg_one_lt_alpha`, `sci_fgm_amh_exp_eq`, `prop4_1_counterexample`, `prop4_1_repaired_of_one_lt`, `prop4_1_repaired_of_lt_one`, `prop4_2_scri_eq_ccri`, `prop4_2_of_common_box_support` |
| Section 4, Propositions 4.3–4.7 | [SurvivalComparison.lean](Papers/arxiv_2502_17215/SurvivalComparison.lean) | `prop4_3_partA`, `prop4_3_partB`, `prop4_4_of_one_lt`, `prop4_4_repaired_of_lt_one`, `prop4_5_of_one_lt`, `prop4_5_of_lt_one`, `prop4_6`, `prop4_7_A`, `prop4_7_B`, `prop4_7_C_repaired`, `prop4_7_D_repaired` |
| Section 5 (`eq5.1`–`eq5.2`), Example 5.1, Propositions 5.1–5.4 | [CoDual.lean](Papers/arxiv_2502_17215/CoDual.lean) | `coCri`, `coCre`, `dcri`, `dcre`, `joeCopula2`, `coCri_joe_amh_exp_eq`, `dcri_joe_amh_exp_eq`, `example5_1_eq5_6_sign_erratum`, `example5_1_dcri_counterexample`, `prop5_1_of_one_lt_of_map_eval_eq`, `prop5_1_repaired_of_lt_one_of_map_eval_eq`, `prop5_2`, `prop5_3_of_one_lt`, `prop5_3_of_lt_one`, `prop5_4` |
| Sections 6–7, trivariate parametric copulas | [TrivariateCopulas.lean](Papers/arxiv_2502_17215/TrivariateCopulas.lean) | `joeCopula3`, `joeCopula3_ge_indep`, `gumbelCopula3`, `gumbelCopula3_ge_indep`, `frankCopula3` |
| Sections 6–7, semiparametric consistency & Table 2 bounds | [Estimation.lean](Papers/arxiv_2502_17215/Estimation.lean) | `semiparametricCcri`, `semiparametricCcri_tendsto_of_one_lt`, `semiparametricCcri_tendsto_of_dominated`, `semiparametricCcri_joe_gumbel_tendsto_of_one_lt`, `semiparametricCcri_joe_gumbel_tendsto_of_lt_one`, `pima_semiparametricCcri_pos`, `pima_joe_le_product` |
| Formalization notes & formal counterexamples | `## Formalization Notes` | Discrepancies verified in `arXiv:2502.17215v1` with Lean counterexamples and amended theorems |

## Formalization Notes

All items below concern compiled statements in Shital Saha and Suchandan Kayal, *Multivariate Rényi inaccuracy measures based on copulas: properties and application*, `arXiv:2502.17215v1`. Every discrepancy is backed by a formal Lean counterexample and a sharp amended theorem.

### 1. Proposition 3.1 (`eq3.6*`, Section 3)

- **Source statement (`arXiv:2502.17215v1`, Proposition 3.1, `eq3.6*`)**: States that under `G₁ = F₁^α`, `G₂ = F₂^β`, and independent `Y₁, Y₂`, the bivariate `CCRI_γ(X, Y)` satisfies bounds involving `ξ(γ, α, β)` and `ψ*(γ, α, β)`.
- **Note**:
  1. `ξ(γ, α, β)` evaluates `∫₀¹ ∫₀¹ min(u, v) (u^α v^β)^{γ - 1} du dv` (the Fréchet–Hoeffding *upper* copula integral), whereas the `max(u + v - 1, 0)` integral requires an additional Beta term `+ B((γ - 1)α + 1, (γ - 1)β + 3) / (((γ - 1)β + 1)((γ - 1)β + 2))` missing from `ψ*(γ, α, β)`.
  2. When `γ > 1`, `ψ(γ) < 0` reverses the integral inequality, so `ψ(γ) log(∫ min ...) ≤ CCRI_γ(X, Y) ≤ ψ(γ) log(∫ max ...)` rather than the printed direction; similarly for `0 < γ < 1`, the printed directions of `ξ` and `ψ*` are swapped, and the closed-form Beta/rational expressions `ξ` and `ψ*` require the domain conditions `(γ - 1)α > -1` and `(γ - 1)β > -1` (whereas the underlying `min(u, v)` and `max(u + v - 1, 0)` integrals converge on wider parameter ranges).
- **Lean witness & repair**: `Papers.arxiv_2502_17215.prop3_1_counterexample` (`Cumulative.lean`, `X = (frechetUpper 2).measure`, `Y = (Beta(2, 1))²`, `γ = 2`); repaired in `prop3_1_repaired_of_one_lt` and `prop3_1_repaired_of_lt_one`.

### 2. Proposition 3.3(B) (Section 3)

- **Source statement (`arXiv:2502.17215v1`, Proposition 3.3(B))**: States that for `0 < γ < 1`, `C_Z = C_Y`, `G_i = F_i^{α_i}`, `H_i = F_i^{β_i}` with `α_i < β_i`, `CCRI_γ(X, Y) ≥ CCRI_γ(X, Z)`.
- **Note**: For `0 < γ < 1`, `u_i^{α_i} ≥ u_i^{β_i}` and `γ - 1 < 0` give `(u_i^{α_i})^{γ - 1} ≤ (u_i^{β_i})^{γ - 1}`, and multiplying by `ψ(γ) > 0` preserves this inequality: `CCRI_γ(X, Y) ≤ CCRI_γ(X, Z)`.
- **Lean witness & repair**: `Papers.arxiv_2502_17215.prop3_3_counterexample` (`CumulativeComparison.lean`, `X = Y = (indep 2).measure`, `Z = (Beta(2, 1))²`, `γ = 1/2`); repaired in `prop3_3_repaired_of_lt_one`.

### 3. Proposition 3.4(B) (Section 3)

- **Source statement (`arXiv:2502.17215v1`, Proposition 3.4(B))**: States that for `0 < γ < 1` and `X ≤_{LO} Y`, `CCRI_γ(Z, X) ≥ CCRI_γ(Z, Y)`.
- **Note**: Since `X ≤_{LO} Y` yields `C_X(F(x)) ≥ C_Y(G(x))`, raising to `γ - 1 < 0` reverses the integrand inequality and `ψ(γ) > 0` preserves that reversal, giving `CCRI_γ(Z, X) ≤ CCRI_γ(Z, Y)`.
- **Lean witness & repair**: `Papers.arxiv_2502_17215.prop3_4_counterexample` (`CumulativeComparison.lean`, `X = Z = (indep 2).measure`, `Y = (Beta(2, 1))²`, `γ = 1/2`); repaired in `prop3_4_repaired_of_lt_one`.

### 4. Proposition 3.6(C)(ii), (D)(i), and (D)(ii) (Section 3)

- **Source statement (`arXiv:2502.17215v1`, Proposition 3.6(C)(ii), (D)(i), (D)(ii))**:
  - `(C)(ii)` prints `CCRI(X, Z) ≥ max{CCRI(X, Z), CCRI(Z, Y)}` under `X ≤_{LO} Z ≤_{LO} Y`, `Z_i =_{st} X_i`, `0 < γ < 1`.
  - `(D)(i)` prints `CCRI(Z, Y) ≤ CCRI(X, Y) ≤ CCRI(X, Z)` under `Y ≤_{LO} Z`, `X ≤_{LO} Z`, `Z_i =_{st} X_i`, `γ > 1`.
  - `(D)(ii)` prints `CCRI(X, Y) ≤ min{CCRI(X, Z), CCRI(Z, Y)}` under the same assumptions for `0 < γ < 1`.
- **Note**:
  - In `(C)(ii)`, the left-hand side is `CCRI(X, Y)`, not `CCRI(X, Z)`.
  - In `(D)(i)`, `X ≤_{LO} Z` with `Z_i =_{st} X_i` implies `C_X ≥ C_Z`, so for `γ > 1` both `CCRI(X, Y) ≤ CCRI(Z, Y)` and `CCRI(X, Y) ≤ CCRI(X, Z)` hold, i.e. `CCRI(X, Y) ≤ min{CCRI(X, Z), CCRI(Z, Y)}` rather than `CCRI(Z, Y) ≤ CCRI(X, Y)`.
  - In `(D)(ii)`, for `0 < γ < 1`, the true ordering is `CCRI(Z, Y) ≤ CCRI(X, Y) ≤ CCRI(X, Z)`.
- **Lean witnesses & repairs**: `prop3_6_C_counterexample`, `prop3_6_D_i_counterexample`, `prop3_6_D_counterexample`; repaired in `prop3_6_C_repaired` and `prop3_6_D_repaired` (`CumulativeComparison.lean`).

### 5. Proposition 4.1 (Section 4)

- **Source statement (`arXiv:2502.17215v1`, Proposition 4.1)**: States Fréchet–Hoeffding bounds for bivariate `SCRI_γ(X, Y)` under `Ḡ₁ = F̄₁^α`, `Ḡ₂ = F̄₂^β`, and independent `Y₁, Y₂` using `ϕ(γ, α, β)` and `φ(γ, α, β)`.
- **Note**: As in Proposition 3.1, `ϕ` and `φ` are swapped in the `γ > 1` and `0 < γ < 1` inequalities, the closed-form Beta/rational expressions for `0 < γ < 1` require the domain conditions `(γ - 1)α > -1` and `(γ - 1)β > -1` (narrower than integrability of the underlying `min(u, v)` and `max(u + v - 1, 0)` integrals), and the first Beta term in `φ(γ, α, β)` prints `-B((γ - 1)α + 1, (γ - 1)β + 2) / ((γ - 1)β + 2)` instead of `-B((γ - 1)α + 1, (γ - 1)β + 3) / ((γ - 1)β + 2)`.
- **Lean witness & repair**: `Papers.arxiv_2502_17215.prop4_1_counterexample` (`Survival.lean`, `X = (frechetUpper 2).measure`, `Y = (Beta(1, 2))²`, `γ = 2`); repaired in `prop4_1_repaired_of_one_lt` and `prop4_1_repaired_of_lt_one`.
- **Related note on Example 4.1 (`eq4.4*`, Section 4)**: For `γ ≥ 1`, the FGM–AMH exponential `SCRI_γ` integral in `eq4.4*` converges unconditionally (`scri_fgm_amh_exp_eq_of_one_le`). For `0 < γ < 1`, convergence holds on `[0, 1]^2` if and only if `scriFgmAmhIntegrableCond γ θ α λ₁ λ₂` holds (`-2 < (γ - 1)λ₁`, `-2 < (γ - 1)λ₂`, and the sharp joint-origin condition when `α = -1`; `integrable_scri_fgm_amh_exp_iff`), and fails outside that boundary (witnessed by `example4_1_not_integrable` at `γ = 1/2, θ = 0, α = 0, λ₁ = 4, λ₂ = 1`).

### 6. Proposition 4.4(B) (Section 4)

- **Source statement (`arXiv:2502.17215v1`, Proposition 4.4(B))**: States that for `0 < γ < 1`, `Ĉ_Z = Ĉ_Y`, `Ḡ_i = F̄_i^{α_i}`, `H̄_i = F̄_i^{β_i}` with `α_i < β_i`, `SCRI_γ(X, Y) ≥ SCRI_γ(X, Z)`.
- **Note**: For `0 < γ < 1`, the true inequality is `SCRI_γ(X, Y) ≤ SCRI_γ(X, Z)`.
- **Lean witness & repair**: `Papers.arxiv_2502_17215.prop4_4_counterexample` (`SurvivalComparison.lean`, `X = Y = (indep 2).measure`, `Z = (Beta(1, 2))²`, `γ = 1/2`); repaired in `prop4_4_repaired_of_lt_one`.

### 7. Proposition 4.7(C)(ii), (D)(i), and (D)(ii) (Section 4)

- **Source statement (`arXiv:2502.17215v1`, Proposition 4.7(C)(ii), (D)(i), (D)(ii))**:
  - `(C)(ii)` prints `SCRI(X, Z) ≤ min{SCRI(X, Z), SCRI(Z, Y)}` under `X ≤_{UO} Z ≤_{UO} Y`, `Z_i =_{st} X_i`, `0 < γ < 1`.
  - `(D)(i)` prints `SCRI(Z, Y) ≥ SCRI(X, Y) ≥ SCRI(X, Z)` under `Y ≤_{UO} Z`, `X ≤_{UO} Z`, `Z_i =_{st} X_i`, `γ > 1`.
  - `(D)(ii)` prints `SCRI(X, Y) ≥ max{SCRI(X, Z), SCRI(Z, Y)}` under the same assumptions for `0 < γ < 1`.
- **Note**:
  - `(C)(ii)` should read `SCRI(X, Y) ≤ min{SCRI(X, Z), SCRI(Z, Y)}`.
  - `(D)(i)` satisfies `SCRI(X, Y) ≥ max{SCRI(X, Z), SCRI(Z, Y)}` (not `SCRI(Z, Y) ≥ SCRI(X, Y)`).
  - `(D)(ii)` satisfies `SCRI(X, Z) ≤ SCRI(X, Y) ≤ SCRI(Z, Y)`.
- **Lean witnesses & repairs**: `prop4_7_C_counterexample`, `prop4_7_D_i_counterexample`, `prop4_7_D_counterexample`; repaired in `prop4_7_C_repaired` and `prop4_7_D_repaired` (`SurvivalComparison.lean`).

### 8. Example 5.1 (`eq5.6*`, Section 5)

- **Source statement (`arXiv:2502.17215v1`, Example 5.1, `eq5.6*`)**: Displays the denominator inside the dual AMH copula factor as `1 + α (1 - u)^{λ₁} (1 - v)^{λ₂}`.
- **Note**: Because the AMH copula in Example 5.1 is `C_Y(u, v) = u v / (1 - α (1 - u)(1 - v))`, its dual copula at `(1 - (1 - u)^{λ₁}, 1 - (1 - v)^{λ₂})` has denominator `1 - α (1 - u)^{λ₁} (1 - v)^{λ₂}`.
- **Lean witnesses & exact identity**: `Papers.arxiv_2502_17215.example5_1_eq5_6_sign_erratum`, `example5_1_dcri_counterexample`, and `dcri_joe_amh_exp_eq` (`CoDual.lean`).

### 9. Proposition 5.1 (Section 5)

- **Source statement (`arXiv:2502.17215v1`, Section 5, Proposition 5.1)**: Claims that if `X ≤_{LO} Y`, then `(A)` for `γ > 1`, `CoCRI_γ(Z, X) ≥ CoCRI_γ(Z, Y)`, and `(B)` for `0 < γ < 1`, `CoCRI_γ(Z, X) ≤ CoCRI_γ(Z, Y)`, without requiring equal marginals `X_i =_{st} Y_i`.
- **Note**:
  1. Without identical marginals `X_i =_{st} Y_i`, `(A)` fails because evaluating `C^*_Y` at `G(F⁻¹(u))` via (`eq5.1`) need not dominate `C^*_X(u)` even when `X ≤_{LO} Y`.
  2. Even with identical marginals `X_i =_{st} Y_i`, for `0 < γ < 1`, `C^*_X ≤ C^*_Y` yields `(C^*_X)^{γ - 1} ≥ (C^*_Y)^{γ - 1}` and `ψ(γ) > 0`, reversing Part `(B)` to `CoCRI_γ(Z, Y) ≤ CoCRI_γ(Z, X)`.
- **Lean witnesses & repairs**: `Papers.arxiv_2502_17215.prop5_1_A_counterexample` (`X = Z = (indep 2).measure`, `Y = (Beta(2, 1))²`, `γ = 2`) and `prop5_1_B_counterexample` (`X = (frechetUpper 2).measure`, `Y = Z = (indep 2).measure`, `γ = 1/2`); repaired under equal marginals in `prop5_1_of_one_lt_of_map_eval_eq` and `prop5_1_repaired_of_lt_one_of_map_eval_eq` (`CoDual.lean`).

### 10. Section 7 (`Table 3`)

- **Source statement (`arXiv:2502.17215v1`, Section 7, `Table 3`)**: Using the `Table 2` fitted trivariate Pima Indians Diabetes copulas (`Frank` with `θ = 1.3776`, `Gumbel–Hougaard` with `φ = 1.1542`, `Joe` with `θ = 1.1977`, and `Product`) at `γ = 3`, `Table 3` prints `CCRI(Y, X) = 2.717615`, `CCRI(Z, X) = 4.328715`, and `CCRI(W, X) = 2.767670`.
- **Note**: Under the copula-only formula (`eq6.1` / `eq2.2`, equal empirical marginals) at `γ = 3`, both `joeCopula3 θ hθ` (`θ ≥ 1`) and `gumbelCopula3 φ hφ` (`φ ≥ 1`) pointwise dominate `MultivariateCopula.indep 3` (`joeCopula3_ge_indep`, `gumbelCopula3_ge_indep`), and `renyiFactor 3 = -1 / 2 < 0` forces `CCRI_3(pimaJoe, pimaFrank) ≤ CCRI_3(pimaProduct, pimaFrank)` and `CCRI_3(pimaGumbel, pimaFrank) ≤ CCRI_3(pimaProduct, pimaFrank)` — incompatible with `CCRI(Z, X) = 4.328715 > 2.767670 = CCRI(W, X)` (numerical quadrature under `eq6.1` gives ≈ `1.9609`, `1.9667`, `2.0036`, respectively). Section 7 does not specify whether distinct marginal transformations (`eq2.1`) were applied in computing `Table 3`.
- **Lean witness**: `Papers.arxiv_2502_17215.pima_joe_le_product` (`Estimation.lean`, backed by `joeCopula3_ge_indep` and `gumbelCopula3_ge_indep` in `TrivariateCopulas.lean`).

## Source & Attribution

- **Title**: *Multivariate Rényi inaccuracy measures based on copulas: properties and application*
- **Authors / Creators**: Shital Saha, Suchandan Kayal
- **Source**: [arXiv:2502.17215](https://arxiv.org/abs/2502.17215) (version `arXiv:2502.17215v1`); arXiv math.ST (2025)
- **Copyright**: Copyright © 2025 Shital Saha, Suchandan Kayal (retained under CC BY 4.0).
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer**: Provided without warranties of any kind (see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md`
  constitute an AI-generated Lean 4 formalization adapted from the source preprint, translating
  and verifying definitions, theorems, proofs, and repaired statements.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.
