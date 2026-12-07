# Formalization of *Witt type Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures* (`arXiv:2512.00064v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies between literal printed formulas in Arindam Chakraborty,
*Witt type Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures*, `arXiv:2512.00064v1`
(`CK_ijtp.tex`), and the mathematically valid forms proved in Lean 4.
Each entry cites the exact compiled location in `CK_ijtp.tex` (`arXiv:2512.00064v1`), states the
compiling Lean counterexample under the paper's standing assumptions, and points to the verified
repair.

### 1. Table 1 Rows 2 and 4 (`CK_ijtp.tex:191-193, 199-201`)

- **Note**: Using the principal branch `(-1)^(-1/2) = -i` and `(κ₁ κ₂)^(-1/2) = 1` over `ℂ`:
  - In Row 2 (Doubly-Hyperbolic / de Sitter, `(κ₁, κ₂) = (-1, -1)`), the printed generators
    `P̃₁ = -κ₁⁻¹/² P₁`, `P̃₂ = (κ₁ κ₂)⁻¹/² P₂`, `J̃ = -κ₂⁻¹/² J` satisfy `[J̃, P̃₁] = -P̃₂ ≠ P̃₂`.
  - In Row 4 (Co-Hyperbolic / Anti-de Sitter, `(κ₁, κ₂) = (1, -1)`), the printed generators
    `P̃₁ = -i κ₁⁻¹/² P₁`, `P̃₂ = i (κ₁ κ₂)⁻¹/² P₂`, `J̃ = -κ₂⁻¹/² J` satisfy `[J̃, P̃₂] = -P̃₁ ≠ P̃₁`
    and `[P̃₁, P̃₂] = -J̃ ≠ J̃`.
- **Counterexamples**: `Papers.arxiv_2512_00064.table1_row2_errata_counterexample` and
  `Papers.arxiv_2512_00064.table1_row4_errata_counterexample` in
  `Papers/arxiv_2512_00064/CayleyKleinAlgebra.lean`.
- **Formalization**: Over `ℝ` with `|κ₁|` and `|κ₂|`, `normalizeCKLieEquiv` establishes the exact Lie
  isomorphism `CayleyKleinLie ℝ κ₁ κ₂ ≃ₗ⁅ℝ⁆ NormalizedCKLie ℝ (ckTypeOfSigns κ₁ κ₂)` for all
  `κ₁ ≠ 0, κ₂ ≠ 0` (`CK_ijtp.tex:188-201` Rows 1 and 3 also agree literally, verified in
  `table1_row1_agreement` and `table1_row3_agreement`).

### 2. Section 3, Theorem 1 and Eq. (4) (`CK_ijtp.tex:224-235`)

- **Note**:
  1. In Theorem 1, the hypothesis `⟨v_j | v_k⟩ = 0` for all `j, k` forces `v_j = 0`, contradicting
     `⟨φ_j | χ_k⟩ = δ_{jk}` (`Orthonormal ℂ v` is required).
  2. For the operator `T` defined in Eq. (4), the proof of Theorem 1 asserts invertibility of `T`
     for all `ϑ` (`"This relation is valid for all ϑ"`), whereas `det(T) = cos²(ϑ/2) - 4 sin²(ϑ/2)`
     vanishes when `tan(ϑ/2) = ±1/2` (e.g., at `ϑ = 2 arctan(1/2)` and `φ = π`).
- **Counterexamples**: `Papers.arxiv_2512_00064.transOp_zero_inner_errata_counterexample` and
  `Papers.arxiv_2512_00064.transOp_not_invertible_errata_counterexample` in
  `Papers/arxiv_2512_00064/BiorthogonalMatrix.lean`.
- **Formalization**: `biorthogonalPair_of_transOp` and `biorthogonalPair_of_transOp_of_ne_zero` require
  `Orthonormal ℂ v` and `cos²(ϑ/2) - 4 sin²(ϑ/2) ≠ 0` (`isUnit_transOp_iff`). For `unitTransOp θ`
  (omitting the extra factor of `2` on the Pauli terms), `det(unitTransOp θ) = cos θ` and
  invertibility holds iff `cos θ ≠ 0` (`isUnit_unitTransOp_iff`).

### 3. Section 3, Equations (5)–(6) (`CK_ijtp.tex:244-260`)

- **Note**:
  1. In Eq. (5), the vectors correspond to the unit-coefficient operator `unitTransOp θ` (with
     coefficient `+1` on `σ₂` rather than `-2` from `T(ϑ, π)` in Eq. (4)). Moreover, the phase
     exponent is printed as `(3/2 - j ϑ)` (for `j = 1, 2`), missing the outer factor `i` grouping
     and yielding `(1/2) ϑ` and `(-1/2) ϑ` only when `i(3/2 - j)ϑ` is meant; additionally, `|χ_j⟩`
     omits the normalization `(cos θ)⁻¹`. Literally taking `3/2 - j ϑ` gives
     `⟪phiLit 0 0, chiLit 0 0⟫ = cos 3 ≠ 1`, while omitting `(cos θ)⁻¹` gives
     `⟪biorthoPhi θ j, biorthoChiUnnorm θ j⟫ = cos θ ≠ 1` (e.g. at `θ = π/3`).
  2. In Eq. (6), the factor `ω^{-δ_{m2}}` (`m ∈ {1, 2, 3}`) corresponds to the unnormalized dual
     vectors `|χ_k⟩` and reverses the denominator placement for the normalized pair: `σ₂^γ` is
     independent of `ω`, whereas `σ₁^γ` and `σ₃^γ` carry `ω⁻¹` (requiring `ω^{1 - δ_{m2}}` on
     normalized `(biorthoPhi θ, biorthoChi θ)`).
- **Counterexamples**: `Papers.arxiv_2512_00064.eq5_literal_not_biorthogonal` and
  `Papers.arxiv_2512_00064.eq5_unnorm_not_biorthogonal` in
  `Papers/arxiv_2512_00064/BiorthogonalMatrix.lean`.
- **Formalization**: `biorthoPhi` (angles `(1/2 - j) θ`, `j ∈ {0, 1}`) and `biorthoChi` satisfy
  `isBiorthogonalPair_biortho` when `cos θ ≠ 0`, and `sigmaGamma_eq_ketBra_biortho` /
  `sigmaGamma_eq_ketBra_unnorm` recover `sigmaGamma (Real.sin θ) m` with factor `ω^{1 - δ_{m2}}`.

### 4. Section 4.1, Eq. (17) item (a) (`CK_ijtp.tex:348`)

- **Note**: Eq. (17) item (a) prints `(dg₁/dz)² = √((1 - g₁²)(g₁² - γ² + 1))` (with `-γ² + 1`
  inside the second factor instead of `+γ² - 1`). For `g₁ = -dn(z; k)`, the square derivative is
  `(1 - g₁²)(g₁² + k² - 1)`, which differs from `(1 - g₁²)(g₁² - k² + 1)` whenever `k' ≠ 0`.
- **Counterexamples**: `Papers.arxiv_2512_00064.eq17a_errata_counterexample_germ` (on
  `TauCeti.meromorphicGerms ℂ z₀`) and `Papers.arxiv_2512_00064.eq17a_errata_counterexample`
  (pointwise on `ℂ`) in `Papers/arxiv_2512_00064/WittElliptic.lean`.
- **Formalization**: `wittODE_sq_eq17` proves `(D g₁)² = (1 - g₁²)(g₁² + γ² - 1)` from the coupled
  first-order system and first integrals.

### 5. Section 4.2, Table 2 Row 2 (`CK_ijtp.tex:429`)

- **Note**: The Hyperbolic row of Table 2 prints `{i dc/γ ∂, -sc/γ ∂, -i nc ∂}`, for which
  `[P₁, P₂] = (-i/γ²) nc ∂ ≠ -i nc ∂ = -J` whenever `γ² ≠ 1`.
- **Counterexample**: `Papers.arxiv_2512_00064.table2_row2_literal_not_hyperbolic` in
  `Papers/arxiv_2512_00064/WittGlaisher.lean`.
- **Formalization**: Removing the `γ⁻¹` factor on `P₁` (giving `{i dc/γ ∂, -sc ∂, -i nc/γ ∂}` or the
  rescaled form `{i dc/γ ∂, -sc ∂, (-i/γ) nc ∂}` in `wittNcScDc .hyperbolic`) satisfies the
  hyperbolic CK brackets (`injective_wittNcScDc`).

### 6. Section 4.2, Table 3 Rows 2 and 4 (`CK_ijtp.tex:457, 459`)

- **Note**:
  - In Row 2 (Hyperbolic), `{ds/(γω) ∂, ns/γ ∂, -i cs/γ ∂}` yields
    `[P₁, P₂] = (i/γ²) ds ∂ ≠ -ds/(γω) ∂`.
  - In Row 4 (Doubly-Hyperbolic), `{ns/γ ∂, cs/ω ∂, ds/(γω) ∂}` yields
    `[J, P₁] = -ds/(γω) ∂` and `[P₁, P₂] = -ns/γ ∂ ≠ ns/γ ∂` (opposite sign).
- **Counterexamples**: `Papers.arxiv_2512_00064.table3_row2_literal_not_hyperbolic` and
  `Papers.arxiv_2512_00064.table3_row4_literal_not_doublyHyperbolic` in
  `Papers/arxiv_2512_00064/WittGlaisher.lean`.
- **Formalization**: `wittNsCsDs .hyperbolic` uses `{ds/(γω) ∂, ns/γ ∂, cs/ω ∂}` and
  `wittNsCsDs .doublyHyperbolic` uses `{-ns/γ ∂, cs/ω ∂, ds/(γω) ∂}`.

### 7. Section 4.2, Remark 2 (`CK_ijtp.tex:465`)

- **Note**: Remark 2 states that `{i ns ∂, i cs ∂, ds ∂}` realizes the unnormalized
  elliptic CK algebra with curvatures `(γ², ω²)`. In fact `[i cs ∂, ds ∂] = ω² (i ns ∂)` and
  `[i ns ∂, ds ∂] = -γ² (i cs ∂)`, corresponding to `(κ₁, κ₂) = (ω², γ²)`, which disagrees with
  `(γ², ω²)` whenever `γ² ≠ ω²` (e.g. `γ = 1/2`).
- **Counterexample**: `Papers.arxiv_2512_00064.remark2_literal_curvatures_erratum` in
  `Papers/arxiv_2512_00064/RemarksPermutations.lean`.
- **Formalization**: `remark2UnnormNsCsDs` formalizes the Lie homomorphism into
  `CayleyKleinLie ℂ (ω²) (γ²)`, and `wittNsCsDs_comp_unnormToEllipticEquiv` reconciles it with
  Table 3 Row 1.

### 8. Section 4.2, Table 4 Row 4 and Section 6 Limits (`CK_ijtp.tex:493`)

- **Note**: The Doubly-Hyperbolic row of Table 4 prints `{sd ∂, -nd ∂, cd ∂}`, for which
  `[P₁, P₂] = +sd ∂ ≠ -sd ∂` (the `i` factors on `P₁, P₂` are missing). The same sign issue passes
  to the `k → 0⁺` trigonometric and `k → 1⁻` hyperbolic limits.
- **Counterexamples**: `Papers.arxiv_2512_00064.table4_row4_literal_not_doublyHyperbolic` in
  `Papers/arxiv_2512_00064/WittGlaisher.lean`, and
  `Papers.arxiv_2512_00064.table4_row4_literal_trig_not_doublyHyperbolic`,
  `Papers.arxiv_2512_00064.table4_row4_literal_hyp_not_doublyHyperbolic` in
  `Papers/arxiv_2512_00064/ModuliLimits.lean`.
- **Formalization**: `wittNdCdSd .doublyHyperbolic` uses `{sd ∂, -i nd ∂, i cd ∂}`, and its limits
  `trigTable4LieHom .doublyHyperbolic` and `hypTable4LieHom .doublyHyperbolic` are injective
  Lie-algebra homomorphisms.

### 9. Section 4.2, Remark 4 (`CK_ijtp.tex:511-514`)

- **Note**: The third matrix printed for Case 2 (`permM₂Lit = [[0, 1, 0], [0, 0, 1], [0, 1, 0]]`)
  repeats its second column, so `det(permM₂Lit) = 0` and `permM₂Lit *ᵥ (k², k'², -1) = (k'², -1, k'²)`
  rather than `(k'², -1, k²)` whenever `k² ≠ k'²`.
- **Counterexample**: `Papers.arxiv_2512_00064.remark4_permM2_erratum` in
  `Papers/arxiv_2512_00064/RemarksPermutations.lean`.
- **Formalization**: `permM₂Repaired = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]` has `IsUnit permM₂Repaired`
  (`isUnit_permMatrices`) and satisfies `permM₂Repaired_mulVec_omegaVec`.

### 10. Section 5, Eq. (38) (`CK_ijtp.tex:599`)

- **Note**: Eq. (38) states `C_E(A) = 2 A` for the elliptic intrinsic Casimir operator
  `[J̃, [J̃, ·]] + [P̃₁, [P̃₁, ·]] + [P̃₂, [P̃₂, ·]]`. Because `ad(X)²` acts negatively on the
  compact rotations of `so(3)` (`[J̃, [J̃, P̃₁]] = -P̃₁`, etc.), `C_E(A) = -2 A` instead.
- **Counterexample**: `Papers.arxiv_2512_00064.intrinsicCasimir_elliptic_ne_two_smul` in
  `Papers/arxiv_2512_00064/CayleyKleinAlgebra.lean`.
- **Formalization**: `intrinsicCasimir_apply` proves `intrinsicCasimir R κ₁ κ₂ A = (-2 * κ₁ * κ₂) • A`
  uniformly across all commutative rings `R` and curvatures `κ₁, κ₂`, yielding `-2 • A` in the
  elliptic case (`intrinsicCasimir_elliptic_apply`) and `+2 • A` in the anti-de Sitter /
  co-hyperbolic case (`intrinsicCasimir_coHyperbolic_apply`).

### 11. Section 6, Eq. (40) (`CK_ijtp.tex:616`)

- **Note**: The middle entry of Eq. (40) (`CK_ijtp.tex:616`) prints `lim_{k' → 1} cn(z; k') = tanh z`
  instead of `lim_{k' → 1} cn(z; k') = sech z` (while `lim_{k → 1⁻} sn(z; k) = tanh z`).
- **Counterexamples**: `Papers.arxiv_2512_00064.line616_errata_sech_ne_tanh` and
  `Papers.arxiv_2512_00064.not_tendsto_jacobiCn_nhdsLT_one_tanh` in
  `Papers/arxiv_2512_00064/ModuliLimits.lean`.
- **Formalization**: `tendsto_jacobiSn_nhdsLT_one` (`→ tanh x`) and `tendsto_jacobiCn_nhdsLT_one`
  (`→ sech x`), together with `complex_neg_I_mul_sin_div_cos_mul_I` and `complex_one_div_cos_mul_I`.

### 12. Appendix, Eq. (44) (`CK_ijtp.tex:650`)

- **Note**: In Eq. (44), the third theta series `1 + 2 ∑_{n ≥ 1} q^{n²} cos(2n u)` is mislabeled
  `Θ₁(u | τ)` instead of `Θ₃(u | τ)`. At `u = 0`, `Θ₁(0 | τ) = 0 ≠ Θ₃(0 | τ)`.
- **Counterexample**: `Papers.arxiv_2512_00064.appendix_line650_theta1_ne_theta3` in
  `Papers/arxiv_2512_00064/LawdenAppendix.lean`.
- **Formalization**: `lawdenTheta₃_eq_theta00` identifies `1 + 2 ∑_{n ≥ 1} q^{n²} cos(2n u)` with
  `τ.theta00 (u / π)` (`jacobi_lawden_formulas`).

## Source & Attribution

- **Title**: *Witt type Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures*
- **Author(s)**: Arindam Chakraborty
- **Copyright**: Copyright © 2025 Arindam Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00064 (`arXiv:2512.00064v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, theorem, table realization, remark calculation, limiting regime, and
appendix formula in `arXiv:2512.00064v1` (`CK_ijtp.tex`) is
formalized and proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses.
Discrepancies in the compiled source text are recorded with compiling counterexamples and verified
repairs in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2512_00064/`)

- `Papers/arxiv_2512_00064.lean`: root umbrella exporting all modules below.
- `Papers/arxiv_2512_00064/CayleyKleinAlgebra.lean`: Section 2 Cayley-Klein parameter algebra
  `CKParamAlg` (`ι₁² = ι₂² = 0`), scaling map `ckCoordMap`, nine CK-spheres `ckSphere`, general Lie
  algebras `CayleyKleinLie R κ₁ κ₂`, normalized algebras `NormalizedCKLie R t` (`CKType`),
  normalization equivalences `normalizeCKLieEquiv` (Table 1), associative/UEA quadratic Casimirs
  `assocCasimir`/`ueaCasimir`, and Section 5 intrinsic Casimir operator `intrinsicCasimir`.
- `Papers/arxiv_2512_00064/BiorthogonalMatrix.lean`: Section 3 bi-orthogonal systems in
  `EuclideanSpace ℂ (Fin 2)`, Theorem 1 (`transOp`), explicit bi-orthogonal basis `(biorthoPhi,
  biorthoChi)`, outer-product realizations of `sigmaGamma`, injective `2 × 2` matrix `LieHom`s
  for all four CK types, and non-vanishing matrix Casimirs `∓(3/4) I₂`.
- `Papers/arxiv_2512_00064/WittElliptic.lean`: Section 4.1 Witt realizations in
  `Derivation ℂ (TauCeti.meromorphicGerms ℂ z₀) (TauCeti.meromorphicGerms ℂ z₀)`, universal
  vanishing of associative quadratic Casimirs on Witt vector fields, coupled ODE system
  `SatisfiesWittODE`, first integrals and squared ODEs, `{sn, cn, dn}` realizations (`wittSnCnDn*`),
  and Lie-algebra isomorphism chains to the matrix realizations.
- `Papers/arxiv_2512_00064/WittGlaisher.lean`: Section 4.2 Glaisher quotients `{nc, sc, dc}`,
  `{ns, cs, ds}`, and `{nd, cd, sd}` on `meromorphicGerms` (`wittNcScDc`, `wittNsCsDs`,
  `wittNdCdSd`, Tables 2–4), injectivity, Casimir vanishing, and Lie isomorphisms to `matrixRange`.
- `Papers/arxiv_2512_00064/RemarksPermutations.lean`: Remarks 2–4 fractional-curvature realization
  `remark2UnnormNsCsDs`, `biortho_of_abs_lt_one` for `|γ| < 1`, permutation matrices `permM₁`,
  `permM₃`, `permM₂Repaired`, 12-element signed-permutation orbit `lambdaOrbitTriple`, and general
  ODE/first-integral reduction `lambdaOrbit_reduction_satisfiesWittODE`.
- `Papers/arxiv_2512_00064/ModuliLimits.lean`: Section 6 trigonometric (`k → 0⁺`) and hyperbolic
  (`k → 1⁻`) limits of the real and meromorphic Witt realizations, plus divergence proofs for the
  singular tables and Remark 5 (`table3_purely_elliptic_no_limits`).
- `Papers/arxiv_2512_00064/LawdenAppendix.lean`: coordinate pullback/pushforward equivalences
  `scaleAlgEquiv` and `scaleWittEquiv` on `meromorphicGerms`, Appendix Lawden theta bridges
  (`lawdenTheta₁`..`lawdenTheta₄` to Mumford theta functions), `jacobi_lawden_formulas`,
  `jacobi_q_products`, and `SL(2, ℤ)` generation by `{modGenP, modGenQ}` with `colMobiusUpper`.
- `Papers/arxiv_2512_00064/ModularWitt.lean`: Section 4.3 `S`-transformation (`τ' = -1/τ`, Table 5)
  and `T`-transformation (`τ' = 1 + τ`, `|λ| ∈ (0, ∞)`) Witt pushforward realizations.

### Reusable `PaperLib` Modules

- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ThetaRealization.lean`: complex Jacobi
  elliptic functions `jacobiSn`, `jacobiCn`, `jacobiDn`, moduli `jacobiModulus`, `jacobiCompModulus`,
  `q`-product formulas, derivatives, meromorphicity, and real-modulus specialization.
- `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/GlaisherModular.lean`: Glaisher's nine
  quotient and reciprocal elliptic functions `jacobiNs`..`jacobiDc`, quadratic identities,
  derivatives, meromorphicity, and modular `S` and `T` transformations on `ℍ`.
